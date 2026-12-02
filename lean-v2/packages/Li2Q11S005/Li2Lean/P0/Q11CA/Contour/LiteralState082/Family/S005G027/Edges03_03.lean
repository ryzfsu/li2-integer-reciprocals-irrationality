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

def q11EdgeS005G027082P03U : Rat := ((-1857091355860172364441 : Rat) / 3426249814061109861250)
def q11EdgeS005G027082P03LogArgument : Rat := ((8551543116484906544173079074158020521242481 : Rat) / 11739187788353789897486491030141994251562500)
def q11EdgeS005G027082P03AtanArgument : Rat := ((-1857091355860172364441 : Rat) / 2258927801518750000000)
theorem q11EdgeS005G027082P03U_exact : q11EdgeS005G027082X - pinnedEdge 3 = q11EdgeS005G027082P03U := by
  have hBridge1 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3426249814061109861250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1137259111712085195361 : Int) * 32 - (20 : Int) * 13704999256244439445000) * (3426249814061109861250 : Int) = (-1857091355860172364441 : Int) * 13704999256244439445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082X - pinnedEdge 3) = N3.frac (-1857091355860172364441) (3426249814061109861250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G027082P03U = N3.frac (-1857091355860172364441) (3426249814061109861250) := by simp only [q11EdgeS005G027082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3426249814061109861250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3426249814061109861250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1857091355860172364441 : Int) * 3426249814061109861250 = (-1857091355860172364441 : Int) * 3426249814061109861250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G027082X - pinnedEdge 3) = q11EdgeS005G027082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G027082P03LogArgument_exact : q11EdgeS005G027082P03U ^ 2 + q11EdgeS005G027082Y ^ 2 = q11EdgeS005G027082P03LogArgument := by
  have hBridge1 : q11EdgeS005G027082P03U = N3.frac (-1857091355860172364441) (3426249814061109861250) := by simp only [q11EdgeS005G027082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3426249814061109861250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (3426249814061109861250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (11739187788353789897486491030141994251562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1857091355860172364441 : Int) * (-1857091355860172364441 : Int) * (11739187788353789897486491030141994251562500 : Int) = (3448788304010573349366477511658020521242481 : Int) * 3426249814061109861250 * 3426249814061109861250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P03U * q11EdgeS005G027082P03U) = N3.frac (3448788304010573349366477511658020521242481) (11739187788353789897486491030141994251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P03U ^ 2) = (q11EdgeS005G027082P03U * q11EdgeS005G027082P03U) := pow_two q11EdgeS005G027082P03U
  have hBridge8 : (q11EdgeS005G027082P03U ^ 2) = N3.frac (3448788304010573349366477511658020521242481) (11739187788353789897486491030141994251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1807142241215000000 : Int) * (1807142241215000000 : Int) * (7513080184546425534391354259290876321 : Int) = (3265763079983573244676225000000000000 : Int) * 2740999851248887889 * 2740999851248887889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G027082Y * q11EdgeS005G027082Y) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G027082Y ^ 2) = (q11EdgeS005G027082Y * q11EdgeS005G027082Y) := pow_two q11EdgeS005G027082Y
  have hBridge16 : (q11EdgeS005G027082Y ^ 2) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := hBridge15.trans hBridge14
  have hInt17 : (11739187788353789897486491030141994251562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11739187788353789897486491030141994251562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((3448788304010573349366477511658020521242481 : Int) * 7513080184546425534391354259290876321 + (3265763079983573244676225000000000000 : Int) * 11739187788353789897486491030141994251562500) * (11739187788353789897486491030141994251562500 : Int) = (8551543116484906544173079074158020521242481 : Int) * 11739187788353789897486491030141994251562500 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G027082P03U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = N3.frac (8551543116484906544173079074158020521242481) (11739187788353789897486491030141994251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082P03LogArgument = N3.frac (8551543116484906544173079074158020521242481) (11739187788353789897486491030141994251562500) := by simp only [q11EdgeS005G027082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11739187788353789897486491030141994251562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11739187788353789897486491030141994251562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8551543116484906544173079074158020521242481 : Int) * 11739187788353789897486491030141994251562500 = (8551543116484906544173079074158020521242481 : Int) * 11739187788353789897486491030141994251562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G027082P03U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = q11EdgeS005G027082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G027082P03AtanArgument_exact : q11EdgeS005G027082P03U / q11EdgeS005G027082Y = q11EdgeS005G027082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G027082P03U = N3.frac (-1857091355860172364441) (3426249814061109861250) := by simp only [q11EdgeS005G027082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3426249814061109861250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2258927801518750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1807142241215000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1857091355860172364441 : Int) * 2740999851248887889 * (2258927801518750000000 : Int) = (-1857091355860172364441 : Int) * 3426249814061109861250 * (1807142241215000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P03U / q11EdgeS005G027082Y) = N3.frac (-1857091355860172364441) (2258927801518750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G027082P03AtanArgument = N3.frac (-1857091355860172364441) (2258927801518750000000) := by simp only [q11EdgeS005G027082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2258927801518750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2258927801518750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1857091355860172364441 : Int) * 2258927801518750000000 = (-1857091355860172364441 : Int) * 2258927801518750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P03U / q11EdgeS005G027082Y) = q11EdgeS005G027082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G027082P03LogK : Int := 0
def q11EdgeS005G027082P03LogDown : Rat := ((800951587241 : Rat) / 1099511627776)
def q11EdgeS005G027082P03LogUp : Rat := ((400475793621 : Rat) / 549755813888)
def q11EdgeS005G027082P03LogY : Rat := ((-298560040535 : Rat) / 1900463215017)
theorem q11EdgeS005G027082P03LogK_exact : logRed q11EdgeS005G027082P03LogArgument = q11EdgeS005G027082P03LogK := by
  have hBridge1 : q11EdgeS005G027082P03LogArgument = N3.frac (8551543116484906544173079074158020521242481) (11739187788353789897486491030141994251562500) := by simp only [q11EdgeS005G027082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11739187788353789897486491030141994251562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (383145875294117630001966364063231931675921 : Int) * 8551543116484906544173079074158020521242481 + (-279106913659864423839225859603856194216672 : Int) * 11739187788353789897486491030141994251562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G027082P03LogArgument.num = (8551543116484906544173079074158020521242481 : Int) ∧ q11EdgeS005G027082P03LogArgument.den = (11739187788353789897486491030141994251562500 : Nat) := N3.canonical hInt2 (383145875294117630001966364063231931675921) (-279106913659864423839225859603856194216672) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 8551543116484906544173079074158020521242481 := by decide +kernel
  have hInt6 : (8551543116484906544173079074158020521242481 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 8551543116484906544173079074158020521242481 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 11739187788353789897486491030141994251562500 := by decide +kernel
  have hInt9 : (11739187788353789897486491030141994251562500 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 11739187788353789897486491030141994251562500 = 143 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (11739187788353789897486491030141994251562500 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5869593894176894948743245515070997125781250 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8551543116484906544173079074158020521242481 : Int) * 2 * (5869593894176894948743245515070997125781250 : Int) = (8551543116484906544173079074158020521242481 : Int) * 11739187788353789897486491030141994251562500 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G027082P03LogArgument / pow2z (-1 : Int)) = N3.frac (8551543116484906544173079074158020521242481) (5869593894176894948743245515070997125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (5869593894176894948743245515070997125781250 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 5869593894176894948743245515070997125781250 < (8551543116484906544173079074158020521242481 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G027082P03LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (142 : Int) - 143 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G027082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G027082P03LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8551543116484906544173079074158020521242481 : Int) - (Nat.log2 11739187788353789897486491030141994251562500 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G027082P03LogArgument (-1) he hBridge43
theorem q11EdgeS005G027082P03LogDown_exact : rdn (q11EdgeS005G027082P03LogArgument / pow2z q11EdgeS005G027082P03LogK) = q11EdgeS005G027082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G027082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G027082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P03LogArgument = N3.frac (8551543116484906544173079074158020521242481) (11739187788353789897486491030141994251562500) := by simp only [q11EdgeS005G027082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (11739187788353789897486491030141994251562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11739187788353789897486491030141994251562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8551543116484906544173079074158020521242481 : Int) * 1 * (11739187788353789897486491030141994251562500 : Int) = (8551543116484906544173079074158020521242481 : Int) * 11739187788353789897486491030141994251562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P03LogArgument / pow2z q11EdgeS005G027082P03LogK) = N3.frac (8551543116484906544173079074158020521242481) (11739187788353789897486491030141994251562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11739187788353789897486491030141994251562500 : Nat) := by decide +kernel
  have hInt17 : (800951587241 : Int) * 11739187788353789897486491030141994251562500 ≤ (8551543116484906544173079074158020521242481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8551543116484906544173079074158020521242481 : Int) * 1099511627776 < ((800951587241 : Int)+1) * 11739187788353789897486491030141994251562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G027082P03LogArgument / pow2z q11EdgeS005G027082P03LogK)) = N3.frac (800951587241) 1099511627776 := root129_rdn_cert (800951587241 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082P03LogDown = N3.frac (800951587241) (1099511627776) := by simp only [q11EdgeS005G027082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (800951587241 : Int) * 1099511627776 = (800951587241 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G027082P03LogArgument / pow2z q11EdgeS005G027082P03LogK)) = q11EdgeS005G027082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082P03LogUp_exact : rup (q11EdgeS005G027082P03LogArgument / pow2z q11EdgeS005G027082P03LogK) = q11EdgeS005G027082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G027082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G027082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P03LogArgument = N3.frac (8551543116484906544173079074158020521242481) (11739187788353789897486491030141994251562500) := by simp only [q11EdgeS005G027082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (11739187788353789897486491030141994251562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11739187788353789897486491030141994251562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8551543116484906544173079074158020521242481 : Int) * 1 * (11739187788353789897486491030141994251562500 : Int) = (8551543116484906544173079074158020521242481 : Int) * 11739187788353789897486491030141994251562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P03LogArgument / pow2z q11EdgeS005G027082P03LogK) = N3.frac (8551543116484906544173079074158020521242481) (11739187788353789897486491030141994251562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11739187788353789897486491030141994251562500 : Nat) := by decide +kernel
  have hInt17 : ((800951587242 : Int)-1) * 11739187788353789897486491030141994251562500 < (8551543116484906544173079074158020521242481 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8551543116484906544173079074158020521242481 : Int) * 1099511627776 ≤ (800951587242 : Int) * 11739187788353789897486491030141994251562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G027082P03LogArgument / pow2z q11EdgeS005G027082P03LogK)) = N3.frac (800951587242) 1099511627776 := root129_rup_cert (800951587242 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082P03LogUp = N3.frac (400475793621) (549755813888) := by simp only [q11EdgeS005G027082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (800951587242 : Int) * 549755813888 = (400475793621 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G027082P03LogArgument / pow2z q11EdgeS005G027082P03LogK)) = q11EdgeS005G027082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082P03LogY_exact : logCoordinate q11EdgeS005G027082P03LogDown = q11EdgeS005G027082P03LogY := by
  have hBridge1 : q11EdgeS005G027082P03LogDown = N3.frac (800951587241) (1099511627776) := by simp only [q11EdgeS005G027082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((800951587241 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-298560040535 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082P03LogDown - (1 : Rat)) = N3.frac (-298560040535) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((800951587241 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1900463215017 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082P03LogDown + (1 : Rat)) = N3.frac (1900463215017) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-298560040535 : Int) * 1099511627776 * (1900463215017 : Int) = (-298560040535 : Int) * 1099511627776 * (1900463215017 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G027082P03LogDown - (1 : Rat)) / (q11EdgeS005G027082P03LogDown + (1 : Rat))) = N3.frac (-298560040535) (1900463215017) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G027082P03LogDown = ((q11EdgeS005G027082P03LogDown - (1 : Rat)) / (q11EdgeS005G027082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G027082P03LogDown = N3.frac (-298560040535) (1900463215017) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G027082P03LogY = N3.frac (-298560040535) (1900463215017) := by simp only [q11EdgeS005G027082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-298560040535 : Int) * 1900463215017 = (-298560040535 : Int) * 1900463215017 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G027082P03LogDown = q11EdgeS005G027082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G027082P03LogH0 : Rat := ((15906540568833105087281281123599297393454867395035716592204858579953858401863742151124533479357655827968784602489722286592116 : Rat) / 15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191)
def q11EdgeS005G027082P03LogH1 : Rat := ((1477820608577089915811832531806204765574333425387327092696705276035157860141352270748461151943756293 : Rat) / 4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319)
def q11EdgeS005G027082P03LogH2 : Rat := ((1231013634162603972730564339537352974800375900514009962319200158939687780896 : Rat) / 6046391752961033563128278464451204174449047613836694677632106246279285671355)
def q11EdgeS005G027082P03LogH3 : Rat := ((48767662998880605025224109657705269572704083440477 : Rat) / 334816877664705406439762516652728956852509449097039)
def q11EdgeS005G027082P03LogH4 : Rat := ((1501170652896245159451452 : Rat) / 13243121582653423905804393)
def q11EdgeS005G027082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P03LogP1 : Rat := ((89138097804260843086225 : Rat) / 3611760431632751974310289)
def q11EdgeS005G027082P03LogP2 : Rat := ((7945600480161971735478910549415431382784750625 : Rat) / 13044813415508002848302435713742686630617251263521)
def q11EdgeS005G027082P03LogP3 : Rat := ((708255712714259753269759035928523635981628294582525421187891997640625 : Rat) / 47114740932163897894506065956762629930771799588337880604925503217760667569)
def q11EdgeS005G027082P03LogP4 : Rat := ((63132566990350155798361564225718680799349753233388180724922300125096136247954061043437890625 : Rat) / 170167157045417566966045713645494784346362000481606105438914708478879854472862305970778270985317441)
def q11EdgeS005G027082P03LogP5 : Rat := ((5627516931019881805376060309338393510493350216539358931362340754625187618310594467942692416055297070674728994140625 : Rat) / 614603004580075642823513599226463011238821391584679661615659564342280952646303611222411506117096824717610425735141697450449)
def q11EdgeS005G027082P03LogP6 : Rat := ((501626154592384044720202023260957231638414706644670552232059151570994710188996120314336852031058713874318458779075572433634630566650390625 : Rat) / 2219798813104920242301933989830575566739937947791630789886824439276528171225523796435264566512823098869305019354016715121399213005932754096528369761)
theorem q11EdgeS005G027082P03LogH6_exact : hsum (q11EdgeS005G027082P03LogY ^ 2) 6 0 = q11EdgeS005G027082P03LogH6 := by
  have hBridge1 : q11EdgeS005G027082P03LogY = N3.frac (-298560040535) (1900463215017) := by simp only [q11EdgeS005G027082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-298560040535 : Int) * (-298560040535 : Int) * (3611760431632751974310289 : Int) = (89138097804260843086225 : Int) * 1900463215017 * 1900463215017 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) = N3.frac (89138097804260843086225) (3611760431632751974310289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P03LogY ^ 2) = (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) := pow_two q11EdgeS005G027082P03LogY
  have hBridge8 : (q11EdgeS005G027082P03LogY ^ 2) = N3.frac (89138097804260843086225) (3611760431632751974310289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G027082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G027082P03LogH5_exact : hsum (q11EdgeS005G027082P03LogY ^ 2) 5 1 = q11EdgeS005G027082P03LogH5 := by
  have hBridge1 : q11EdgeS005G027082P03LogY = N3.frac (-298560040535) (1900463215017) := by simp only [q11EdgeS005G027082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-298560040535 : Int) * (-298560040535 : Int) * (3611760431632751974310289 : Int) = (89138097804260843086225 : Int) * 1900463215017 * 1900463215017 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) = N3.frac (89138097804260843086225) (3611760431632751974310289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P03LogY ^ 2) = (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) := pow_two q11EdgeS005G027082P03LogY
  have hBridge8 : (q11EdgeS005G027082P03LogY ^ 2) = N3.frac (89138097804260843086225) (3611760431632751974310289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (89138097804260843086225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3611760431632751974310289 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH6)) = q11EdgeS005G027082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P03LogY ^ 2) 5 0 q11EdgeS005G027082P03LogH6 q11EdgeS005G027082P03LogH5 q11EdgeS005G027082P03LogH6_exact hBridge32
theorem q11EdgeS005G027082P03LogH4_exact : hsum (q11EdgeS005G027082P03LogY ^ 2) 4 2 = q11EdgeS005G027082P03LogH4 := by
  have hBridge1 : q11EdgeS005G027082P03LogY = N3.frac (-298560040535) (1900463215017) := by simp only [q11EdgeS005G027082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-298560040535 : Int) * (-298560040535 : Int) * (3611760431632751974310289 : Int) = (89138097804260843086225 : Int) * 1900463215017 * 1900463215017 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) = N3.frac (89138097804260843086225) (3611760431632751974310289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P03LogY ^ 2) = (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) := pow_two q11EdgeS005G027082P03LogY
  have hBridge8 : (q11EdgeS005G027082P03LogY ^ 2) = N3.frac (89138097804260843086225) (3611760431632751974310289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P03LogH4 = N3.frac (1501170652896245159451452) (13243121582653423905804393) := by simp only [q11EdgeS005G027082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (39729364747960271717413179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (89138097804260843086225 : Int) * (1 : Int) * (39729364747960271717413179 : Int) = (89138097804260843086225 : Int) * 3611760431632751974310289 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH5) = N3.frac (89138097804260843086225) (39729364747960271717413179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39729364747960271717413179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13243121582653423905804393 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 39729364747960271717413179 + (89138097804260843086225 : Int) * 9) * (13243121582653423905804393 : Int) = (1501170652896245159451452 : Int) * 9 * 39729364747960271717413179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH5)) = N3.frac (1501170652896245159451452) (13243121582653423905804393) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13243121582653423905804393 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13243121582653423905804393 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1501170652896245159451452 : Int) * 13243121582653423905804393 = (1501170652896245159451452 : Int) * 13243121582653423905804393 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH5)) = q11EdgeS005G027082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P03LogY ^ 2) 4 1 q11EdgeS005G027082P03LogH5 q11EdgeS005G027082P03LogH4 q11EdgeS005G027082P03LogH5_exact hBridge32
theorem q11EdgeS005G027082P03LogH3_exact : hsum (q11EdgeS005G027082P03LogY ^ 2) 3 3 = q11EdgeS005G027082P03LogH3 := by
  have hBridge1 : q11EdgeS005G027082P03LogY = N3.frac (-298560040535) (1900463215017) := by simp only [q11EdgeS005G027082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-298560040535 : Int) * (-298560040535 : Int) * (3611760431632751974310289 : Int) = (89138097804260843086225 : Int) * 1900463215017 * 1900463215017 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) = N3.frac (89138097804260843086225) (3611760431632751974310289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P03LogY ^ 2) = (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) := pow_two q11EdgeS005G027082P03LogY
  have hBridge8 : (q11EdgeS005G027082P03LogY ^ 2) = N3.frac (89138097804260843086225) (3611760431632751974310289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P03LogH3 = N3.frac (48767662998880605025224109657705269572704083440477) (334816877664705406439762516652728956852509449097039) := by simp only [q11EdgeS005G027082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P03LogH4 = N3.frac (1501170652896245159451452) (13243121582653423905804393) := by simp only [q11EdgeS005G027082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13243121582653423905804393 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47830982523529343777108930950389850978929921299577 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (89138097804260843086225 : Int) * (1501170652896245159451452 : Int) * (47830982523529343777108930950389850978929921299577 : Int) = (133811496478751606873596958187916941967737448700 : Int) * 3611760431632751974310289 * 13243121582653423905804393 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH4) = N3.frac (133811496478751606873596958187916941967737448700) (47830982523529343777108930950389850978929921299577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47830982523529343777108930950389850978929921299577 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (334816877664705406439762516652728956852509449097039 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47830982523529343777108930950389850978929921299577 + (133811496478751606873596958187916941967737448700 : Int) * 7) * (334816877664705406439762516652728956852509449097039 : Int) = (48767662998880605025224109657705269572704083440477 : Int) * 7 * 47830982523529343777108930950389850978929921299577 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH4)) = N3.frac (48767662998880605025224109657705269572704083440477) (334816877664705406439762516652728956852509449097039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (334816877664705406439762516652728956852509449097039 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (334816877664705406439762516652728956852509449097039 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48767662998880605025224109657705269572704083440477 : Int) * 334816877664705406439762516652728956852509449097039 = (48767662998880605025224109657705269572704083440477 : Int) * 334816877664705406439762516652728956852509449097039 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH4)) = q11EdgeS005G027082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P03LogY ^ 2) 3 2 q11EdgeS005G027082P03LogH4 q11EdgeS005G027082P03LogH3 q11EdgeS005G027082P03LogH4_exact hBridge32
theorem q11EdgeS005G027082P03LogH2_exact : hsum (q11EdgeS005G027082P03LogY ^ 2) 2 4 = q11EdgeS005G027082P03LogH2 := by
  have hBridge1 : q11EdgeS005G027082P03LogY = N3.frac (-298560040535) (1900463215017) := by simp only [q11EdgeS005G027082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-298560040535 : Int) * (-298560040535 : Int) * (3611760431632751974310289 : Int) = (89138097804260843086225 : Int) * 1900463215017 * 1900463215017 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) = N3.frac (89138097804260843086225) (3611760431632751974310289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P03LogY ^ 2) = (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) := pow_two q11EdgeS005G027082P03LogY
  have hBridge8 : (q11EdgeS005G027082P03LogY ^ 2) = N3.frac (89138097804260843086225) (3611760431632751974310289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P03LogH2 = N3.frac (1231013634162603972730564339537352974800375900514009962319200158939687780896) (6046391752961033563128278464451204174449047613836694677632106246279285671355) := by simp only [q11EdgeS005G027082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P03LogH3 = N3.frac (48767662998880605025224109657705269572704083440477) (334816877664705406439762516652728956852509449097039) := by simp only [q11EdgeS005G027082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (334816877664705406439762516652728956852509449097039 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1209278350592206712625655692890240834889809522767338935526421249255857134271 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (89138097804260843086225 : Int) * (48767662998880605025224109657705269572704083440477 : Int) * (1209278350592206712625655692890240834889809522767338935526421249255857134271 : Int) = (4347056714079452020981729329422427982113275549334205358555781936766129325 : Int) * 3611760431632751974310289 * 334816877664705406439762516652728956852509449097039 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH3) = N3.frac (4347056714079452020981729329422427982113275549334205358555781936766129325) (1209278350592206712625655692890240834889809522767338935526421249255857134271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1209278350592206712625655692890240834889809522767338935526421249255857134271 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6046391752961033563128278464451204174449047613836694677632106246279285671355 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1209278350592206712625655692890240834889809522767338935526421249255857134271 + (4347056714079452020981729329422427982113275549334205358555781936766129325 : Int) * 5) * (6046391752961033563128278464451204174449047613836694677632106246279285671355 : Int) = (1231013634162603972730564339537352974800375900514009962319200158939687780896 : Int) * 5 * 1209278350592206712625655692890240834889809522767338935526421249255857134271 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH3)) = N3.frac (1231013634162603972730564339537352974800375900514009962319200158939687780896) (6046391752961033563128278464451204174449047613836694677632106246279285671355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6046391752961033563128278464451204174449047613836694677632106246279285671355 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6046391752961033563128278464451204174449047613836694677632106246279285671355 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1231013634162603972730564339537352974800375900514009962319200158939687780896 : Int) * 6046391752961033563128278464451204174449047613836694677632106246279285671355 = (1231013634162603972730564339537352974800375900514009962319200158939687780896 : Int) * 6046391752961033563128278464451204174449047613836694677632106246279285671355 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH3)) = q11EdgeS005G027082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P03LogY ^ 2) 2 3 q11EdgeS005G027082P03LogH3 q11EdgeS005G027082P03LogH2 q11EdgeS005G027082P03LogH3_exact hBridge32
theorem q11EdgeS005G027082P03LogH1_exact : hsum (q11EdgeS005G027082P03LogY ^ 2) 1 5 = q11EdgeS005G027082P03LogH1 := by
  have hBridge1 : q11EdgeS005G027082P03LogY = N3.frac (-298560040535) (1900463215017) := by simp only [q11EdgeS005G027082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-298560040535 : Int) * (-298560040535 : Int) * (3611760431632751974310289 : Int) = (89138097804260843086225 : Int) * 1900463215017 * 1900463215017 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) = N3.frac (89138097804260843086225) (3611760431632751974310289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P03LogY ^ 2) = (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) := pow_two q11EdgeS005G027082P03LogY
  have hBridge8 : (q11EdgeS005G027082P03LogY ^ 2) = N3.frac (89138097804260843086225) (3611760431632751974310289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P03LogH1 = N3.frac (1477820608577089915811832531806204765574333425387327092696705276035157860141352270748461151943756293) (4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319) := by simp only [q11EdgeS005G027082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P03LogH2 = N3.frac (1231013634162603972730564339537352974800375900514009962319200158939687780896) (6046391752961033563128278464451204174449047613836694677632106246279285671355) := by simp only [q11EdgeS005G027082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6046391752961033563128278464451204174449047613836694677632106246279285671355 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (89138097804260843086225 : Int) * (1231013634162603972730564339537352974800375900514009962319200158939687780896 : Int) * (4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319 : Int) = (21946042744072953991219203950304943944347421266919301719323881271407994095752541887358166847151520 : Int) * 3611760431632751974310289 * 6046391752961033563128278464451204174449047613836694677632106246279285671355 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH2) = N3.frac (21946042744072953991219203950304943944347421266919301719323881271407994095752541887358166847151520) (4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319 + (21946042744072953991219203950304943944347421266919301719323881271407994095752541887358166847151520 : Int) * 3) * (4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319 : Int) = (1477820608577089915811832531806204765574333425387327092696705276035157860141352270748461151943756293 : Int) * 3 * 4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH2)) = N3.frac (1477820608577089915811832531806204765574333425387327092696705276035157860141352270748461151943756293) (4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1477820608577089915811832531806204765574333425387327092696705276035157860141352270748461151943756293 : Int) * 4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319 = (1477820608577089915811832531806204765574333425387327092696705276035157860141352270748461151943756293 : Int) * 4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH2)) = q11EdgeS005G027082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P03LogY ^ 2) 1 4 q11EdgeS005G027082P03LogH2 q11EdgeS005G027082P03LogH1 q11EdgeS005G027082P03LogH2_exact hBridge32
theorem q11EdgeS005G027082P03LogH0_exact : hsum (q11EdgeS005G027082P03LogY ^ 2) 0 6 = q11EdgeS005G027082P03LogH0 := by
  have hBridge1 : q11EdgeS005G027082P03LogY = N3.frac (-298560040535) (1900463215017) := by simp only [q11EdgeS005G027082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-298560040535 : Int) * (-298560040535 : Int) * (3611760431632751974310289 : Int) = (89138097804260843086225 : Int) * 1900463215017 * 1900463215017 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) = N3.frac (89138097804260843086225) (3611760431632751974310289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P03LogY ^ 2) = (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) := pow_two q11EdgeS005G027082P03LogY
  have hBridge8 : (q11EdgeS005G027082P03LogY ^ 2) = N3.frac (89138097804260843086225) (3611760431632751974310289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082P03LogH0 = N3.frac (15906540568833105087281281123599297393454867395035716592204858579953858401863742151124533479357655827968784602489722286592116) (15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191) := by simp only [q11EdgeS005G027082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082P03LogH1 = N3.frac (1477820608577089915811832531806204765574333425387327092696705276035157860141352270748461151943756293) (4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319) := by simp only [q11EdgeS005G027082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (89138097804260843086225 : Int) * (1477820608577089915811832531806204765574333425387327092696705276035157860141352270748461151943756293 : Int) * (15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191 : Int) = (131730117944496921477765410120080104991785011028938610736263095168647283941949463082638155685503993550117008621085385363925 : Int) * 3611760431632751974310289 * 4367623697499050885461839983567699464889958012361223372932144184291249598136799186583308955289814319 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH1) = N3.frac (131730117944496921477765410120080104991785011028938610736263095168647283941949463082638155685503993550117008621085385363925) (15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191 + (131730117944496921477765410120080104991785011028938610736263095168647283941949463082638155685503993550117008621085385363925 : Int) * 1) * (15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191 : Int) = (15906540568833105087281281123599297393454867395035716592204858579953858401863742151124533479357655827968784602489722286592116 : Int) * 1 * 15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH1)) = N3.frac (15906540568833105087281281123599297393454867395035716592204858579953858401863742151124533479357655827968784602489722286592116) (15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15906540568833105087281281123599297393454867395035716592204858579953858401863742151124533479357655827968784602489722286592116 : Int) * 15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191 = (15906540568833105087281281123599297393454867395035716592204858579953858401863742151124533479357655827968784602489722286592116 : Int) * 15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082P03LogY ^ 2) * q11EdgeS005G027082P03LogH1)) = q11EdgeS005G027082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082P03LogY ^ 2) 0 5 q11EdgeS005G027082P03LogH1 q11EdgeS005G027082P03LogH0 q11EdgeS005G027082P03LogH1_exact hBridge32
theorem q11EdgeS005G027082P03LogP0_exact : (q11EdgeS005G027082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P03LogP0 := by
  have hBridge1 : q11EdgeS005G027082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G027082P03LogP1_exact : (q11EdgeS005G027082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P03LogP1 := by
  have hBridge1 : q11EdgeS005G027082P03LogP1 = N3.frac (89138097804260843086225) (3611760431632751974310289) := by simp only [q11EdgeS005G027082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P03LogY = N3.frac (-298560040535) (1900463215017) := by simp only [q11EdgeS005G027082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-298560040535 : Int) * (-298560040535 : Int) * (3611760431632751974310289 : Int) = (89138097804260843086225 : Int) * 1900463215017 * 1900463215017 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) = N3.frac (89138097804260843086225) (3611760431632751974310289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P03LogY ^ 2) = (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) := pow_two q11EdgeS005G027082P03LogY
  have hBridge10 : (q11EdgeS005G027082P03LogY ^ 2) = N3.frac (89138097804260843086225) (3611760431632751974310289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (89138097804260843086225 : Int) * (3611760431632751974310289 : Int) = (89138097804260843086225 : Int) * 1 * 3611760431632751974310289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P03LogP0 * (q11EdgeS005G027082P03LogY ^ 2)) = N3.frac (89138097804260843086225) (3611760431632751974310289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (89138097804260843086225 : Int) * 3611760431632751974310289 = (89138097804260843086225 : Int) * 3611760431632751974310289 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P03LogP0 * (q11EdgeS005G027082P03LogY ^ 2)) = q11EdgeS005G027082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P03LogY ^ 2) 0 q11EdgeS005G027082P03LogP0 q11EdgeS005G027082P03LogP1 q11EdgeS005G027082P03LogP0_exact hBridge19
theorem q11EdgeS005G027082P03LogP2_exact : (q11EdgeS005G027082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P03LogP2 := by
  have hBridge1 : q11EdgeS005G027082P03LogP2 = N3.frac (7945600480161971735478910549415431382784750625) (13044813415508002848302435713742686630617251263521) := by simp only [q11EdgeS005G027082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P03LogP1 = N3.frac (89138097804260843086225) (3611760431632751974310289) := by simp only [q11EdgeS005G027082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P03LogY = N3.frac (-298560040535) (1900463215017) := by simp only [q11EdgeS005G027082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-298560040535 : Int) * (-298560040535 : Int) * (3611760431632751974310289 : Int) = (89138097804260843086225 : Int) * 1900463215017 * 1900463215017 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) = N3.frac (89138097804260843086225) (3611760431632751974310289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P03LogY ^ 2) = (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) := pow_two q11EdgeS005G027082P03LogY
  have hBridge10 : (q11EdgeS005G027082P03LogY ^ 2) = N3.frac (89138097804260843086225) (3611760431632751974310289) := hBridge9.trans hBridge8
  have hInt11 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13044813415508002848302435713742686630617251263521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (89138097804260843086225 : Int) * (89138097804260843086225 : Int) * (13044813415508002848302435713742686630617251263521 : Int) = (7945600480161971735478910549415431382784750625 : Int) * 3611760431632751974310289 * 3611760431632751974310289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P03LogP1 * (q11EdgeS005G027082P03LogY ^ 2)) = N3.frac (7945600480161971735478910549415431382784750625) (13044813415508002848302435713742686630617251263521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13044813415508002848302435713742686630617251263521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13044813415508002848302435713742686630617251263521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7945600480161971735478910549415431382784750625 : Int) * 13044813415508002848302435713742686630617251263521 = (7945600480161971735478910549415431382784750625 : Int) * 13044813415508002848302435713742686630617251263521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P03LogP1 * (q11EdgeS005G027082P03LogY ^ 2)) = q11EdgeS005G027082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P03LogY ^ 2) 1 q11EdgeS005G027082P03LogP1 q11EdgeS005G027082P03LogP2 q11EdgeS005G027082P03LogP1_exact hBridge19
theorem q11EdgeS005G027082P03LogP3_exact : (q11EdgeS005G027082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P03LogP3 := by
  have hBridge1 : q11EdgeS005G027082P03LogP3 = N3.frac (708255712714259753269759035928523635981628294582525421187891997640625) (47114740932163897894506065956762629930771799588337880604925503217760667569) := by simp only [q11EdgeS005G027082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P03LogP2 = N3.frac (7945600480161971735478910549415431382784750625) (13044813415508002848302435713742686630617251263521) := by simp only [q11EdgeS005G027082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P03LogY = N3.frac (-298560040535) (1900463215017) := by simp only [q11EdgeS005G027082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-298560040535 : Int) * (-298560040535 : Int) * (3611760431632751974310289 : Int) = (89138097804260843086225 : Int) * 1900463215017 * 1900463215017 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) = N3.frac (89138097804260843086225) (3611760431632751974310289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P03LogY ^ 2) = (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) := pow_two q11EdgeS005G027082P03LogY
  have hBridge10 : (q11EdgeS005G027082P03LogY ^ 2) = N3.frac (89138097804260843086225) (3611760431632751974310289) := hBridge9.trans hBridge8
  have hInt11 : (13044813415508002848302435713742686630617251263521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (47114740932163897894506065956762629930771799588337880604925503217760667569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7945600480161971735478910549415431382784750625 : Int) * (89138097804260843086225 : Int) * (47114740932163897894506065956762629930771799588337880604925503217760667569 : Int) = (708255712714259753269759035928523635981628294582525421187891997640625 : Int) * 13044813415508002848302435713742686630617251263521 * 3611760431632751974310289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P03LogP2 * (q11EdgeS005G027082P03LogY ^ 2)) = N3.frac (708255712714259753269759035928523635981628294582525421187891997640625) (47114740932163897894506065956762629930771799588337880604925503217760667569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47114740932163897894506065956762629930771799588337880604925503217760667569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (47114740932163897894506065956762629930771799588337880604925503217760667569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (708255712714259753269759035928523635981628294582525421187891997640625 : Int) * 47114740932163897894506065956762629930771799588337880604925503217760667569 = (708255712714259753269759035928523635981628294582525421187891997640625 : Int) * 47114740932163897894506065956762629930771799588337880604925503217760667569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P03LogP2 * (q11EdgeS005G027082P03LogY ^ 2)) = q11EdgeS005G027082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P03LogY ^ 2) 2 q11EdgeS005G027082P03LogP2 q11EdgeS005G027082P03LogP3 q11EdgeS005G027082P03LogP2_exact hBridge19
theorem q11EdgeS005G027082P03LogP4_exact : (q11EdgeS005G027082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P03LogP4 := by
  have hBridge1 : q11EdgeS005G027082P03LogP4 = N3.frac (63132566990350155798361564225718680799349753233388180724922300125096136247954061043437890625) (170167157045417566966045713645494784346362000481606105438914708478879854472862305970778270985317441) := by simp only [q11EdgeS005G027082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P03LogP3 = N3.frac (708255712714259753269759035928523635981628294582525421187891997640625) (47114740932163897894506065956762629930771799588337880604925503217760667569) := by simp only [q11EdgeS005G027082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P03LogY = N3.frac (-298560040535) (1900463215017) := by simp only [q11EdgeS005G027082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-298560040535 : Int) * (-298560040535 : Int) * (3611760431632751974310289 : Int) = (89138097804260843086225 : Int) * 1900463215017 * 1900463215017 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) = N3.frac (89138097804260843086225) (3611760431632751974310289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P03LogY ^ 2) = (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) := pow_two q11EdgeS005G027082P03LogY
  have hBridge10 : (q11EdgeS005G027082P03LogY ^ 2) = N3.frac (89138097804260843086225) (3611760431632751974310289) := hBridge9.trans hBridge8
  have hInt11 : (47114740932163897894506065956762629930771799588337880604925503217760667569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (170167157045417566966045713645494784346362000481606105438914708478879854472862305970778270985317441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (708255712714259753269759035928523635981628294582525421187891997640625 : Int) * (89138097804260843086225 : Int) * (170167157045417566966045713645494784346362000481606105438914708478879854472862305970778270985317441 : Int) = (63132566990350155798361564225718680799349753233388180724922300125096136247954061043437890625 : Int) * 47114740932163897894506065956762629930771799588337880604925503217760667569 * 3611760431632751974310289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P03LogP3 * (q11EdgeS005G027082P03LogY ^ 2)) = N3.frac (63132566990350155798361564225718680799349753233388180724922300125096136247954061043437890625) (170167157045417566966045713645494784346362000481606105438914708478879854472862305970778270985317441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (170167157045417566966045713645494784346362000481606105438914708478879854472862305970778270985317441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (170167157045417566966045713645494784346362000481606105438914708478879854472862305970778270985317441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (63132566990350155798361564225718680799349753233388180724922300125096136247954061043437890625 : Int) * 170167157045417566966045713645494784346362000481606105438914708478879854472862305970778270985317441 = (63132566990350155798361564225718680799349753233388180724922300125096136247954061043437890625 : Int) * 170167157045417566966045713645494784346362000481606105438914708478879854472862305970778270985317441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P03LogP3 * (q11EdgeS005G027082P03LogY ^ 2)) = q11EdgeS005G027082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P03LogY ^ 2) 3 q11EdgeS005G027082P03LogP3 q11EdgeS005G027082P03LogP4 q11EdgeS005G027082P03LogP3_exact hBridge19
theorem q11EdgeS005G027082P03LogP5_exact : (q11EdgeS005G027082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P03LogP5 := by
  have hBridge1 : q11EdgeS005G027082P03LogP5 = N3.frac (5627516931019881805376060309338393510493350216539358931362340754625187618310594467942692416055297070674728994140625) (614603004580075642823513599226463011238821391584679661615659564342280952646303611222411506117096824717610425735141697450449) := by simp only [q11EdgeS005G027082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P03LogP4 = N3.frac (63132566990350155798361564225718680799349753233388180724922300125096136247954061043437890625) (170167157045417566966045713645494784346362000481606105438914708478879854472862305970778270985317441) := by simp only [q11EdgeS005G027082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P03LogY = N3.frac (-298560040535) (1900463215017) := by simp only [q11EdgeS005G027082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-298560040535 : Int) * (-298560040535 : Int) * (3611760431632751974310289 : Int) = (89138097804260843086225 : Int) * 1900463215017 * 1900463215017 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) = N3.frac (89138097804260843086225) (3611760431632751974310289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P03LogY ^ 2) = (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) := pow_two q11EdgeS005G027082P03LogY
  have hBridge10 : (q11EdgeS005G027082P03LogY ^ 2) = N3.frac (89138097804260843086225) (3611760431632751974310289) := hBridge9.trans hBridge8
  have hInt11 : (170167157045417566966045713645494784346362000481606105438914708478879854472862305970778270985317441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (614603004580075642823513599226463011238821391584679661615659564342280952646303611222411506117096824717610425735141697450449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (63132566990350155798361564225718680799349753233388180724922300125096136247954061043437890625 : Int) * (89138097804260843086225 : Int) * (614603004580075642823513599226463011238821391584679661615659564342280952646303611222411506117096824717610425735141697450449 : Int) = (5627516931019881805376060309338393510493350216539358931362340754625187618310594467942692416055297070674728994140625 : Int) * 170167157045417566966045713645494784346362000481606105438914708478879854472862305970778270985317441 * 3611760431632751974310289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P03LogP4 * (q11EdgeS005G027082P03LogY ^ 2)) = N3.frac (5627516931019881805376060309338393510493350216539358931362340754625187618310594467942692416055297070674728994140625) (614603004580075642823513599226463011238821391584679661615659564342280952646303611222411506117096824717610425735141697450449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (614603004580075642823513599226463011238821391584679661615659564342280952646303611222411506117096824717610425735141697450449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (614603004580075642823513599226463011238821391584679661615659564342280952646303611222411506117096824717610425735141697450449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5627516931019881805376060309338393510493350216539358931362340754625187618310594467942692416055297070674728994140625 : Int) * 614603004580075642823513599226463011238821391584679661615659564342280952646303611222411506117096824717610425735141697450449 = (5627516931019881805376060309338393510493350216539358931362340754625187618310594467942692416055297070674728994140625 : Int) * 614603004580075642823513599226463011238821391584679661615659564342280952646303611222411506117096824717610425735141697450449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P03LogP4 * (q11EdgeS005G027082P03LogY ^ 2)) = q11EdgeS005G027082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P03LogY ^ 2) 4 q11EdgeS005G027082P03LogP4 q11EdgeS005G027082P03LogP5 q11EdgeS005G027082P03LogP4_exact hBridge19
theorem q11EdgeS005G027082P03LogP6_exact : (q11EdgeS005G027082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P03LogP6 := by
  have hBridge1 : q11EdgeS005G027082P03LogP6 = N3.frac (501626154592384044720202023260957231638414706644670552232059151570994710188996120314336852031058713874318458779075572433634630566650390625) (2219798813104920242301933989830575566739937947791630789886824439276528171225523796435264566512823098869305019354016715121399213005932754096528369761) := by simp only [q11EdgeS005G027082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082P03LogP5 = N3.frac (5627516931019881805376060309338393510493350216539358931362340754625187618310594467942692416055297070674728994140625) (614603004580075642823513599226463011238821391584679661615659564342280952646303611222411506117096824717610425735141697450449) := by simp only [q11EdgeS005G027082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P03LogY = N3.frac (-298560040535) (1900463215017) := by simp only [q11EdgeS005G027082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-298560040535 : Int) * (-298560040535 : Int) * (3611760431632751974310289 : Int) = (89138097804260843086225 : Int) * 1900463215017 * 1900463215017 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) = N3.frac (89138097804260843086225) (3611760431632751974310289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P03LogY ^ 2) = (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) := pow_two q11EdgeS005G027082P03LogY
  have hBridge10 : (q11EdgeS005G027082P03LogY ^ 2) = N3.frac (89138097804260843086225) (3611760431632751974310289) := hBridge9.trans hBridge8
  have hInt11 : (614603004580075642823513599226463011238821391584679661615659564342280952646303611222411506117096824717610425735141697450449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2219798813104920242301933989830575566739937947791630789886824439276528171225523796435264566512823098869305019354016715121399213005932754096528369761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5627516931019881805376060309338393510493350216539358931362340754625187618310594467942692416055297070674728994140625 : Int) * (89138097804260843086225 : Int) * (2219798813104920242301933989830575566739937947791630789886824439276528171225523796435264566512823098869305019354016715121399213005932754096528369761 : Int) = (501626154592384044720202023260957231638414706644670552232059151570994710188996120314336852031058713874318458779075572433634630566650390625 : Int) * 614603004580075642823513599226463011238821391584679661615659564342280952646303611222411506117096824717610425735141697450449 * 3611760431632751974310289 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082P03LogP5 * (q11EdgeS005G027082P03LogY ^ 2)) = N3.frac (501626154592384044720202023260957231638414706644670552232059151570994710188996120314336852031058713874318458779075572433634630566650390625) (2219798813104920242301933989830575566739937947791630789886824439276528171225523796435264566512823098869305019354016715121399213005932754096528369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2219798813104920242301933989830575566739937947791630789886824439276528171225523796435264566512823098869305019354016715121399213005932754096528369761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2219798813104920242301933989830575566739937947791630789886824439276528171225523796435264566512823098869305019354016715121399213005932754096528369761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (501626154592384044720202023260957231638414706644670552232059151570994710188996120314336852031058713874318458779075572433634630566650390625 : Int) * 2219798813104920242301933989830575566739937947791630789886824439276528171225523796435264566512823098869305019354016715121399213005932754096528369761 = (501626154592384044720202023260957231638414706644670552232059151570994710188996120314336852031058713874318458779075572433634630566650390625 : Int) * 2219798813104920242301933989830575566739937947791630789886824439276528171225523796435264566512823098869305019354016715121399213005932754096528369761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082P03LogP5 * (q11EdgeS005G027082P03LogY ^ 2)) = q11EdgeS005G027082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P03LogY ^ 2) 5 q11EdgeS005G027082P03LogP5 q11EdgeS005G027082P03LogP6 q11EdgeS005G027082P03LogP5_exact hBridge19
def q11EdgeS005G027082P03LogPositive : QI := ⟨((-348348242225 : Rat) / 1099511627776), ((-348348242063 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G027082P03LogPositive_exact : logPos q11EdgeS005G027082P03LogArgument q11EdgeS005G027082P03LogK = q11EdgeS005G027082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G027082P03LogArgument q11EdgeS005G027082P03LogK q11EdgeS005G027082P03LogDown q11EdgeS005G027082P03LogUp q11EdgeS005G027082P03LogY q11EdgeS005G027082P03LogH0 q11EdgeS005G027082P03LogP6 q11EdgeS005G027082P03LogPositive
    q11EdgeS005G027082P03LogDown_exact q11EdgeS005G027082P03LogUp_exact q11EdgeS005G027082P03LogY_exact q11EdgeS005G027082P03LogH0_exact q11EdgeS005G027082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P03LogDown = N3.frac (800951587241) (1099511627776) := by simp only [q11EdgeS005G027082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P03LogUp = N3.frac (400475793621) (549755813888) := by simp only [q11EdgeS005G027082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P03LogY = N3.frac (-298560040535) (1900463215017) := by simp only [q11EdgeS005G027082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G027082P03LogH0 = N3.frac (15906540568833105087281281123599297393454867395035716592204858579953858401863742151124533479357655827968784602489722286592116) (15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191) := by simp only [q11EdgeS005G027082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P03LogP6 = N3.frac (501626154592384044720202023260957231638414706644670552232059151570994710188996120314336852031058713874318458779075572433634630566650390625) (2219798813104920242301933989830575566739937947791630789886824439276528171225523796435264566512823098869305019354016715121399213005932754096528369761) := by simp only [q11EdgeS005G027082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (800951587241 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G027082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1900463215017 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-298560040535 : Int) * 1 < (0 : Int) * 1900463215017 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G027082P03LogY) = N3.frac (298560040535) (1900463215017) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-298560040535) (1900463215017))
  have hInt18 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29979446985779535659323308869960391890845278650223258264981132622234352028860742839484262917216155501709875252645021322071532143814944247 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-298560040535 : Int) * (15906540568833105087281281123599297393454867395035716592204858579953858401863742151124533479357655827968784602489722286592116 : Int) * (29979446985779535659323308869960391890845278650223258264981132622234352028860742839484262917216155501709875252645021322071532143814944247 : Int) = (-4749057397002433812508614005208536574887405053154913403541454642654966502890089176186528811429986309760939317634015347805835039971422060 : Int) * 1900463215017 * 15774810450888608165803515713479217288463082384006777981468595484785211117921792688041895323672151834418667593868636901228191 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogH0) = N3.frac (-4749057397002433812508614005208536574887405053154913403541454642654966502890089176186528811429986309760939317634015347805835039971422060) (29979446985779535659323308869960391890845278650223258264981132622234352028860742839484262917216155501709875252645021322071532143814944247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (29979446985779535659323308869960391890845278650223258264981132622234352028860742839484262917216155501709875252645021322071532143814944247 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29979446985779535659323308869960391890845278650223258264981132622234352028860742839484262917216155501709875252645021322071532143814944247 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-4749057397002433812508614005208536574887405053154913403541454642654966502890089176186528811429986309760939317634015347805835039971422060 : Int) * (29979446985779535659323308869960391890845278650223258264981132622234352028860742839484262917216155501709875252645021322071532143814944247 : Int) = (-9498114794004867625017228010417073149774810106309826807082909285309933005780178352373057622859972619521878635268030695611670079942844120 : Int) * 1 * 29979446985779535659323308869960391890845278650223258264981132622234352028860742839484262917216155501709875252645021322071532143814944247 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogH0)) = N3.frac (-9498114794004867625017228010417073149774810106309826807082909285309933005780178352373057622859972619521878635268030695611670079942844120) (29979446985779535659323308869960391890845278650223258264981132622234352028860742839484262917216155501709875252645021322071532143814944247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2219798813104920242301933989830575566739937947791630789886824439276528171225523796435264566512823098869305019354016715121399213005932754096528369761 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4218645989044297435826496115150325824694149325795163746153761583436119017793030423143202341989940622834140274577950014912371747804788562545193582754339823900937 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (298560040535 : Int) * (501626154592384044720202023260957231638414706644670552232059151570994710188996120314336852031058713874318458779075572433634630566650390625 : Int) * (4218645989044297435826496115150325824694149325795163746153761583436119017793030423143202341989940622834140274577950014912371747804788562545193582754339823900937 : Int) = (149765525048518356793950768798180403960866479278972973916124415019553889604297259192006147484037186693281485948579529515614283899358890644173583984375 : Int) * 1900463215017 * 2219798813104920242301933989830575566739937947791630789886824439276528171225523796435264566512823098869305019354016715121399213005932754096528369761 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G027082P03LogY) * q11EdgeS005G027082P03LogP6) = N3.frac (149765525048518356793950768798180403960866479278972973916124415019553889604297259192006147484037186693281485948579529515614283899358890644173583984375) (4218645989044297435826496115150325824694149325795163746153761583436119017793030423143202341989940622834140274577950014912371747804788562545193582754339823900937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1900463215017 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-298560040535 : Int) * (-298560040535 : Int) * (3611760431632751974310289 : Int) = (89138097804260843086225 : Int) * 1900463215017 * 1900463215017 := by decide +kernel
  have hBridge37 : (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) = N3.frac (89138097804260843086225) (3611760431632751974310289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G027082P03LogY ^ 2) = (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogY) := pow_two q11EdgeS005G027082P03LogY
  have hBridge39 : (q11EdgeS005G027082P03LogY ^ 2) = N3.frac (89138097804260843086225) (3611760431632751974310289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3611760431632751974310289 - (89138097804260843086225 : Int) * 1) * (3611760431632751974310289 : Int) = (3522622333828491131224064 : Int) * 1 * 3611760431632751974310289 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G027082P03LogY ^ 2)) = N3.frac (3522622333828491131224064) (3611760431632751974310289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4218645989044297435826496115150325824694149325795163746153761583436119017793030423143202341989940622834140274577950014912371747804788562545193582754339823900937 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3611760431632751974310289 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4114529980828606428881396521451250936562212144248298066382338185324435891547638175297989535732797979868675331726414691376296268775871561423615656227430845120512 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3522622333828491131224064 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (149765525048518356793950768798180403960866479278972973916124415019553889604297259192006147484037186693281485948579529515614283899358890644173583984375 : Int) * 3611760431632751974310289 * (4114529980828606428881396521451250936562212144248298066382338185324435891547638175297989535732797979868675331726414691376296268775871561423615656227430845120512 : Int) = (149765525048518356793950768798180403960866479278972973916124415019553889604297259192006147484037186693281485948579529515614283899358890644173583984375 : Int) * 4218645989044297435826496115150325824694149325795163746153761583436119017793030423143202341989940622834140274577950014912371747804788562545193582754339823900937 * (3522622333828491131224064 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G027082P03LogY) * q11EdgeS005G027082P03LogP6) / ((1 : Rat) - (q11EdgeS005G027082P03LogY ^ 2))) = N3.frac (149765525048518356793950768798180403960866479278972973916124415019553889604297259192006147484037186693281485948579529515614283899358890644173583984375) (4114529980828606428881396521451250936562212144248298066382338185324435891547638175297989535732797979868675331726414691376296268775871561423615656227430845120512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4114529980828606428881396521451250936562212144248298066382338185324435891547638175297989535732797979868675331726414691376296268775871561423615656227430845120512 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2057264990414303214440698260725625468281106072124149033191169092662217945773819087648994767866398989934337665863207345688148134387935780711807828113715422560256 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (149765525048518356793950768798180403960866479278972973916124415019553889604297259192006147484037186693281485948579529515614283899358890644173583984375 : Int) * (2057264990414303214440698260725625468281106072124149033191169092662217945773819087648994767866398989934337665863207345688148134387935780711807828113715422560256 : Int) = (149765525048518356793950768798180403960866479278972973916124415019553889604297259192006147484037186693281485948579529515614283899358890644173583984375 : Int) * 1 * 4114529980828606428881396521451250936562212144248298066382338185324435891547638175297989535732797979868675331726414691376296268775871561423615656227430845120512 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G027082P03LogY) * q11EdgeS005G027082P03LogP6) / ((1 : Rat) - (q11EdgeS005G027082P03LogY ^ 2)))) = N3.frac (149765525048518356793950768798180403960866479278972973916124415019553889604297259192006147484037186693281485948579529515614283899358890644173583984375) (2057264990414303214440698260725625468281106072124149033191169092662217945773819087648994767866398989934337665863207345688148134387935780711807828113715422560256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G027082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G027082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G027082P03LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G027082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((400475793621 : Int) * 1099511627776 - (800951587241 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G027082P03LogUp - q11EdgeS005G027082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (800951587241 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (800951587241 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (800951587241 : Int) = (1 : Int) * 1099511627776 * (800951587241 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082P03LogUp - q11EdgeS005G027082P03LogDown) / q11EdgeS005G027082P03LogDown) = N3.frac (1) (800951587241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (29979446985779535659323308869960391890845278650223258264981132622234352028860742839484262917216155501709875252645021322071532143814944247 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2057264990414303214440698260725625468281106072124149033191169092662217945773819087648994767866398989934337665863207345688148134387935780711807828113715422560256 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-9498114794004867625017228010417073149774810106309826807082909285309933005780178352373057622859972619521878635268030695611670079942844120 : Int) * 2057264990414303214440698260725625468281106072124149033191169092662217945773819087648994767866398989934337665863207345688148134387935780711807828113715422560256 - (149765525048518356793950768798180403960866479278972973916124415019553889604297259192006147484037186693281485948579529515614283899358890644173583984375 : Int) * 29979446985779535659323308869960391890845278650223258264981132622234352028860742839484262917216155501709875252645021322071532143814944247) * (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 : Int) = (-50187406965474463043899114409046287662847762445707502944246429787322003243236840630114704946777721067571605999526580194175161131778224917893593397293085684152395 : Int) * 29979446985779535659323308869960391890845278650223258264981132622234352028860742839484262917216155501709875252645021322071532143814944247 * 2057264990414303214440698260725625468281106072124149033191169092662217945773819087648994767866398989934337665863207345688148134387935780711807828113715422560256 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P03LogY) * q11EdgeS005G027082P03LogP6) / ((1 : Rat) - (q11EdgeS005G027082P03LogY ^ 2))))) = N3.frac (-50187406965474463043899114409046287662847762445707502944246429787322003243236840630114704946777721067571605999526580194175161131778224917893593397293085684152395) (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G027082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-50187406965474463043899114409046287662847762445707502944246429787322003243236840630114704946777721067571605999526580194175161131778224917893593397293085684152395 : Int) * 1 + (0 : Int) * 158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712) * (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 : Int) = (-50187406965474463043899114409046287662847762445707502944246429787322003243236840630114704946777721067571605999526580194175161131778224917893593397293085684152395 : Int) * 158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P03LogY) * q11EdgeS005G027082P03LogP6) / ((1 : Rat) - (q11EdgeS005G027082P03LogY ^ 2))))) + ((q11EdgeS005G027082P03LogK : Rat) * L2.lo)) = N3.frac (-50187406965474463043899114409046287662847762445707502944246429787322003243236840630114704946777721067571605999526580194175161131778224917893593397293085684152395) (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (29979446985779535659323308869960391890845278650223258264981132622234352028860742839484262917216155501709875252645021322071532143814944247 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2057264990414303214440698260725625468281106072124149033191169092662217945773819087648994767866398989934337665863207345688148134387935780711807828113715422560256 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-9498114794004867625017228010417073149774810106309826807082909285309933005780178352373057622859972619521878635268030695611670079942844120 : Int) * 2057264990414303214440698260725625468281106072124149033191169092662217945773819087648994767866398989934337665863207345688148134387935780711807828113715422560256 + (149765525048518356793950768798180403960866479278972973916124415019553889604297259192006147484037186693281485948579529515614283899358890644173583984375 : Int) * 29979446985779535659323308869960391890845278650223258264981132622234352028860742839484262917216155501709875252645021322071532143814944247) * (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 : Int) = (-50187406942410572186427287462777869267927980235734065135284591804238843330225541631052927031208774355029879248761231358093913586373625197392324238090353750558645 : Int) * 29979446985779535659323308869960391890845278650223258264981132622234352028860742839484262917216155501709875252645021322071532143814944247 * 2057264990414303214440698260725625468281106072124149033191169092662217945773819087648994767866398989934337665863207345688148134387935780711807828113715422560256 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P03LogY) * q11EdgeS005G027082P03LogP6) / ((1 : Rat) - (q11EdgeS005G027082P03LogY ^ 2))))) = N3.frac (-50187406942410572186427287462777869267927980235734065135284591804238843330225541631052927031208774355029879248761231358093913586373625197392324238090353750558645) (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (800951587241 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-50187406942410572186427287462777869267927980235734065135284591804238843330225541631052927031208774355029879248761231358093913586373625197392324238090353750558645 : Int) * 800951587241 + (1 : Int) * 158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712) * (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 : Int) = (-50187406942212795683096334938915557215570368818154764158236964155194380226221135464916543330267179085803215911940452780751935826513626610209786580413151810930613 : Int) * 158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 * 800951587241 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P03LogY) * q11EdgeS005G027082P03LogP6) / ((1 : Rat) - (q11EdgeS005G027082P03LogY ^ 2))))) + ((q11EdgeS005G027082P03LogUp - q11EdgeS005G027082P03LogDown) / q11EdgeS005G027082P03LogDown)) = N3.frac (-50187406942212795683096334938915557215570368818154764158236964155194380226221135464916543330267179085803215911940452780751935826513626610209786580413151810930613) (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G027082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-50187406942212795683096334938915557215570368818154764158236964155194380226221135464916543330267179085803215911940452780751935826513626610209786580413151810930613 : Int) * 1 + (0 : Int) * 158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712) * (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 : Int) = (-50187406942212795683096334938915557215570368818154764158236964155194380226221135464916543330267179085803215911940452780751935826513626610209786580413151810930613 : Int) * 158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P03LogY) * q11EdgeS005G027082P03LogP6) / ((1 : Rat) - (q11EdgeS005G027082P03LogY ^ 2))))) + ((q11EdgeS005G027082P03LogUp - q11EdgeS005G027082P03LogDown) / q11EdgeS005G027082P03LogDown)) + ((q11EdgeS005G027082P03LogK : Rat) * L2.hi)) = N3.frac (-50187406942212795683096334938915557215570368818154764158236964155194380226221135464916543330267179085803215911940452780751935826513626610209786580413151810930613) (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 : Nat) := by decide +kernel
  have hInt114 : (-348348242225 : Int) * 158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 ≤ (-50187406965474463043899114409046287662847762445707502944246429787322003243236840630114704946777721067571605999526580194175161131778224917893593397293085684152395 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-50187406965474463043899114409046287662847762445707502944246429787322003243236840630114704946777721067571605999526580194175161131778224917893593397293085684152395 : Int) * 1099511627776 < ((-348348242225 : Int)+1) * 158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P03LogY) * q11EdgeS005G027082P03LogP6) / ((1 : Rat) - (q11EdgeS005G027082P03LogY ^ 2))))) + ((q11EdgeS005G027082P03LogK : Rat) * L2.lo))) = N3.frac (-348348242225) 1099511627776 := root129_rdn_cert (-348348242225 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 : Nat) := by decide +kernel
  have hInt118 : ((-348348242063 : Int)-1) * 158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 < (-50187406942212795683096334938915557215570368818154764158236964155194380226221135464916543330267179085803215911940452780751935826513626610209786580413151810930613 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-50187406942212795683096334938915557215570368818154764158236964155194380226221135464916543330267179085803215911940452780751935826513626610209786580413151810930613 : Int) * 1099511627776 ≤ (-348348242063 : Int) * 158409404261901347511933766075873161057645167553559475555720020134990781824584069748972597125712722224944000271466965617987406347871055114809202764756087537139712 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P03LogY) * q11EdgeS005G027082P03LogP6) / ((1 : Rat) - (q11EdgeS005G027082P03LogY ^ 2))))) + ((q11EdgeS005G027082P03LogUp - q11EdgeS005G027082P03LogDown) / q11EdgeS005G027082P03LogDown)) + ((q11EdgeS005G027082P03LogK : Rat) * L2.hi))) = N3.frac (-348348242063) 1099511627776 := root129_rup_cert (-348348242063 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G027082P03LogPositive.lo = N3.frac (-348348242225) (1099511627776) := by simp only [q11EdgeS005G027082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G027082P03LogPositive.hi = N3.frac (-348348242063) (1099511627776) := by simp only [q11EdgeS005G027082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-348348242225 : Int) * 1099511627776 = (-348348242225 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G027082P03LogY) * q11EdgeS005G027082P03LogP6) / ((1 : Rat) - (q11EdgeS005G027082P03LogY ^ 2))))) + ((q11EdgeS005G027082P03LogK : Rat) * L2.lo))) = q11EdgeS005G027082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-348348242063 : Int) * 1099511627776 = (-348348242063 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G027082P03LogY * q11EdgeS005G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G027082P03LogY) * q11EdgeS005G027082P03LogP6) / ((1 : Rat) - (q11EdgeS005G027082P03LogY ^ 2))))) + ((q11EdgeS005G027082P03LogUp - q11EdgeS005G027082P03LogDown) / q11EdgeS005G027082P03LogDown)) + ((q11EdgeS005G027082P03LogK : Rat) * L2.hi))) = q11EdgeS005G027082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G027082P03LogValue : QI := ⟨((-348348242225 : Rat) / 1099511627776), ((-348348242063 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G027082P03LogValue_exact : logI q11EdgeS005G027082P03LogArgument = q11EdgeS005G027082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G027082P03LogArgument q11EdgeS005G027082P03LogK q11EdgeS005G027082P03LogPositive q11EdgeS005G027082P03LogValue q11EdgeS005G027082P03LogK_exact q11EdgeS005G027082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P03LogArgument = N3.frac (8551543116484906544173079074158020521242481) (11739187788353789897486491030141994251562500) := by simp only [q11EdgeS005G027082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (11739187788353789897486491030141994251562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 11739187788353789897486491030141994251562500 < (8551543116484906544173079074158020521242481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G027082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P03LogPositive.lo = N3.frac (-348348242225) (1099511627776) := by simp only [q11EdgeS005G027082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G027082P03LogPositive.hi = N3.frac (-348348242063) (1099511627776) := by simp only [q11EdgeS005G027082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G027082P03LogValue.lo = N3.frac (-348348242225) (1099511627776) := by simp only [q11EdgeS005G027082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G027082P03LogValue.hi = N3.frac (-348348242063) (1099511627776) := by simp only [q11EdgeS005G027082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-348348242225 : Int) * 1099511627776 = (-348348242225 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082P03LogPositive.lo = q11EdgeS005G027082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-348348242063 : Int) * 1099511627776 = (-348348242063 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G027082P03LogPositive.hi = q11EdgeS005G027082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G027082P03AtanMagnitude : Rat := ((1857091355860172364441 : Rat) / 2258927801518750000000)
def q11EdgeS005G027082P03AtanReduced : Rat := ((1857091355860172364441 : Rat) / 2258927801518750000000)
def q11EdgeS005G027082P03AtanRatio : Rat := ((651582018884439457764 : Rat) / 14606985273655517093323)
def q11EdgeS005G027082P03AtanDown : Rat := ((24523267217 : Rat) / 549755813888)
def q11EdgeS005G027082P03AtanUp : Rat := ((49046534435 : Rat) / 1099511627776)
def q11EdgeS005G027082P03AtanIndex : Nat := 3
theorem q11EdgeS005G027082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G027082P03AtanArgument = q11EdgeS005G027082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G027082P03AtanArgument = N3.frac (-1857091355860172364441) (2258927801518750000000) := by simp only [q11EdgeS005G027082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (2258927801518750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1857091355860172364441 : Int) * 1 < (0 : Int) * 2258927801518750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G027082P03AtanArgument) = N3.frac (1857091355860172364441) (2258927801518750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1857091355860172364441) (2258927801518750000000))
  have hBridge8 : q11EdgeS005G027082P03AtanMagnitude = N3.frac (1857091355860172364441) (2258927801518750000000) := by simp only [q11EdgeS005G027082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2258927801518750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2258927801518750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1857091355860172364441 : Int) * 2258927801518750000000 = (1857091355860172364441 : Int) * 2258927801518750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G027082P03AtanArgument) = q11EdgeS005G027082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G027082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082P03AtanMagnitude = q11EdgeS005G027082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G027082P03AtanMagnitude = N3.frac (1857091355860172364441) (2258927801518750000000) := by simp only [q11EdgeS005G027082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2258927801518750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1857091355860172364441 : Int) * 1 ≤ (1 : Int) * 2258927801518750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G027082P03AtanReduced = N3.frac (1857091355860172364441) (2258927801518750000000) := by simp only [q11EdgeS005G027082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2258927801518750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2258927801518750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1857091355860172364441 : Int) * 2258927801518750000000 = (1857091355860172364441 : Int) * 2258927801518750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G027082P03AtanMagnitude = q11EdgeS005G027082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G027082P03AtanIndex_exact : atIdx q11EdgeS005G027082P03AtanReduced = q11EdgeS005G027082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G027082P03AtanReduced = N3.frac (1857091355860172364441) (2258927801518750000000) := by simp only [q11EdgeS005G027082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2258927801518750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2258927801518750000000 ≤ (1857091355860172364441 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2258927801518750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2258927801518750000000 ≤ (1857091355860172364441 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (2258927801518750000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 2258927801518750000000 ≤ (1857091355860172364441 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G027082P03AtanIndex]
theorem q11EdgeS005G027082P03AtanRatio_exact : (q11EdgeS005G027082P03AtanReduced - (q11EdgeS005G027082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082P03AtanReduced * ((q11EdgeS005G027082P03AtanIndex : Rat) / 4)) = q11EdgeS005G027082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G027082P03AtanReduced = N3.frac (1857091355860172364441) (2258927801518750000000) := by simp only [q11EdgeS005G027082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G027082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G027082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G027082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G027082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2258927801518750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2258927801518750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1857091355860172364441 : Int) * 4 - (3 : Int) * 2258927801518750000000) * (2258927801518750000000 : Int) = (162895504721109864441 : Int) * 2258927801518750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082P03AtanReduced - ((q11EdgeS005G027082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (162895504721109864441) (2258927801518750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2258927801518750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1857091355860172364441 : Int) * (3 : Int) * (9035711206075000000000 : Int) = (5571274067580517093323 : Int) * 2258927801518750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082P03AtanReduced * ((q11EdgeS005G027082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5571274067580517093323) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 9035711206075000000000 + (5571274067580517093323 : Int) * 1) * (9035711206075000000000 : Int) = (14606985273655517093323 : Int) * 1 * 9035711206075000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G027082P03AtanReduced * ((q11EdgeS005G027082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (14606985273655517093323) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2258927801518750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14606985273655517093323 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14606985273655517093323 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (162895504721109864441 : Int) * 9035711206075000000000 * (14606985273655517093323 : Int) = (651582018884439457764 : Int) * 2258927801518750000000 * (14606985273655517093323 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G027082P03AtanReduced - ((q11EdgeS005G027082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P03AtanReduced * ((q11EdgeS005G027082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (651582018884439457764) (14606985273655517093323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G027082P03AtanRatio = N3.frac (651582018884439457764) (14606985273655517093323) := by simp only [q11EdgeS005G027082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (14606985273655517093323 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (14606985273655517093323 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (651582018884439457764 : Int) * 14606985273655517093323 = (651582018884439457764 : Int) * 14606985273655517093323 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082P03AtanReduced - ((q11EdgeS005G027082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082P03AtanReduced * ((q11EdgeS005G027082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082P03AtanDown_exact : rdn q11EdgeS005G027082P03AtanRatio = q11EdgeS005G027082P03AtanDown := by
  have hBridge1 : q11EdgeS005G027082P03AtanRatio = N3.frac (651582018884439457764) (14606985273655517093323) := by simp only [q11EdgeS005G027082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (14606985273655517093323 : Nat) := by decide +kernel
  have hInt3 : (49046534434 : Int) * 14606985273655517093323 ≤ (651582018884439457764 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (651582018884439457764 : Int) * 1099511627776 < ((49046534434 : Int)+1) * 14606985273655517093323 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G027082P03AtanRatio) = N3.frac (49046534434) 1099511627776 := root129_rdn_cert (49046534434 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P03AtanDown = N3.frac (24523267217) (549755813888) := by simp only [q11EdgeS005G027082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (49046534434 : Int) * 549755813888 = (24523267217 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G027082P03AtanRatio) = q11EdgeS005G027082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G027082P03AtanUp_exact : rup q11EdgeS005G027082P03AtanRatio = q11EdgeS005G027082P03AtanUp := by
  have hBridge1 : q11EdgeS005G027082P03AtanRatio = N3.frac (651582018884439457764) (14606985273655517093323) := by simp only [q11EdgeS005G027082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (14606985273655517093323 : Nat) := by decide +kernel
  have hInt3 : ((49046534435 : Int)-1) * 14606985273655517093323 < (651582018884439457764 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (651582018884439457764 : Int) * 1099511627776 ≤ (49046534435 : Int) * 14606985273655517093323 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G027082P03AtanRatio) = N3.frac (49046534435) 1099511627776 := root129_rup_cert (49046534435 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082P03AtanUp = N3.frac (49046534435) (1099511627776) := by simp only [q11EdgeS005G027082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (49046534435 : Int) * 1099511627776 = (49046534435 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G027082P03AtanRatio) = q11EdgeS005G027082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G027082P03AtanH0 : Rat := ((8732000218479541027370881981280156550512384351731703336521538319700987371529380956893172234694779509896584641776812882917 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G027082P03AtanH1 : Rat := ((9625483497815792121621837509168180219222607567116033068921951723194121164571666783633665961254587 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G027082P03AtanH2 : Rat := ((19104490886477539079962875310809539327395968485466526555156269805832592037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G027082P03AtanH3 : Rat := ((9029068710412110861820907814270238959574255302655 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G027082P03AtanH4 : Rat := ((3319133488225262748116183 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G027082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082P03AtanP1 : Rat := ((601390634996386925089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G027082P03AtanP2 : Rat := ((361670695861357486169955337340312497657921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G027082P03AtanP3 : Rat := ((217505369443646907252492575977047048953598298415647419374479969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G027082P03AtanP4 : Rat := ((130805692244838547075017988930685345326604136214664860658551944610926486110334042241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G027082P03AtanP5 : Rat := ((78665318320265418533056647575765390880481608932528872358247040031731182451548469582001175129149828684449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G027082P03AtanP6 : Rat := ((47308585736817329732146926129998057635138276996342834402529101331052532179558930275985818033118447379650350304335269182240961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G027082P03AtanH6_exact : hsum (-q11EdgeS005G027082P03AtanDown ^ 2) 6 0 = q11EdgeS005G027082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G027082P03AtanDown = N3.frac (24523267217) (549755813888) := by simp only [q11EdgeS005G027082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24523267217 : Int) * (24523267217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (601390634996386925089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P03AtanDown ^ 2) = (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) := pow_two q11EdgeS005G027082P03AtanDown
  have hBridge8 : (q11EdgeS005G027082P03AtanDown ^ 2) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P03AtanDown ^ 2)) = N3.frac (-601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G027082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G027082P03AtanH5_exact : hsum (-q11EdgeS005G027082P03AtanDown ^ 2) 5 1 = q11EdgeS005G027082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G027082P03AtanDown = N3.frac (24523267217) (549755813888) := by simp only [q11EdgeS005G027082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24523267217 : Int) * (24523267217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (601390634996386925089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P03AtanDown ^ 2) = (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) := pow_two q11EdgeS005G027082P03AtanDown
  have hBridge8 : (q11EdgeS005G027082P03AtanDown ^ 2) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P03AtanDown ^ 2)) = N3.frac (-601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-601390634996386925089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH6)) = q11EdgeS005G027082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P03AtanDown ^ 2) 5 0 q11EdgeS005G027082P03AtanH6 q11EdgeS005G027082P03AtanH5 q11EdgeS005G027082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_402db7d503e505be : q11EdgeS005G027082P03AtanH4 = N3.frac (3319133488225262748116183) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P03AtanH4_exact : hsum (-q11EdgeS005G027082P03AtanDown ^ 2) 4 2 = q11EdgeS005G027082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G027082P03AtanDown = N3.frac (24523267217) (549755813888) := by simp only [q11EdgeS005G027082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24523267217 : Int) * (24523267217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (601390634996386925089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P03AtanDown ^ 2) = (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) := pow_two q11EdgeS005G027082P03AtanDown
  have hBridge8 : (q11EdgeS005G027082P03AtanDown ^ 2) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P03AtanDown ^ 2)) = N3.frac (-601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P03AtanH4 = N3.frac (3319133488225262748116183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_402db7d503e505be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-601390634996386925089 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-601390634996386925089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH5) = N3.frac (-601390634996386925089) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-601390634996386925089 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3319133488225262748116183 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH5)) = N3.frac (3319133488225262748116183) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3319133488225262748116183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3319133488225262748116183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH5)) = q11EdgeS005G027082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P03AtanDown ^ 2) 4 1 q11EdgeS005G027082P03AtanH5 q11EdgeS005G027082P03AtanH4 q11EdgeS005G027082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d521b4a55f1f4358 : q11EdgeS005G027082P03AtanH3 = N3.frac (9029068710412110861820907814270238959574255302655) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P03AtanH3_exact : hsum (-q11EdgeS005G027082P03AtanDown ^ 2) 3 3 = q11EdgeS005G027082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G027082P03AtanDown = N3.frac (24523267217) (549755813888) := by simp only [q11EdgeS005G027082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24523267217 : Int) * (24523267217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (601390634996386925089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P03AtanDown ^ 2) = (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) := pow_two q11EdgeS005G027082P03AtanDown
  have hBridge8 : (q11EdgeS005G027082P03AtanDown ^ 2) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P03AtanDown ^ 2)) = N3.frac (-601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P03AtanH3 = N3.frac (9029068710412110861820907814270238959574255302655) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d521b4a55f1f4358
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P03AtanH4 = N3.frac (3319133488225262748116183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_402db7d503e505be
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-601390634996386925089 : Int) * (3319133488225262748116183 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1996095796121563509198869737394603506689615287 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH4) = N3.frac (-1996095796121563509198869737394603506689615287) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1996095796121563509198869737394603506689615287 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9029068710412110861820907814270238959574255302655 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH4)) = N3.frac (9029068710412110861820907814270238959574255302655) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9029068710412110861820907814270238959574255302655 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9029068710412110861820907814270238959574255302655 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH4)) = q11EdgeS005G027082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P03AtanDown ^ 2) 3 2 q11EdgeS005G027082P03AtanH4 q11EdgeS005G027082P03AtanH3 q11EdgeS005G027082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_581b7a3ff6c6654b : q11EdgeS005G027082P03AtanH2 = N3.frac (19104490886477539079962875310809539327395968485466526555156269805832592037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P03AtanH2_exact : hsum (-q11EdgeS005G027082P03AtanDown ^ 2) 2 4 = q11EdgeS005G027082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G027082P03AtanDown = N3.frac (24523267217) (549755813888) := by simp only [q11EdgeS005G027082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24523267217 : Int) * (24523267217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (601390634996386925089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P03AtanDown ^ 2) = (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) := pow_two q11EdgeS005G027082P03AtanDown
  have hBridge8 : (q11EdgeS005G027082P03AtanDown ^ 2) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P03AtanDown ^ 2)) = N3.frac (-601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P03AtanH2 = N3.frac (19104490886477539079962875310809539327395968485466526555156269805832592037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_581b7a3ff6c6654b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P03AtanH3 = N3.frac (9029068710412110861820907814270238959574255302655) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d521b4a55f1f4358
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-601390634996386925089 : Int) * (9029068710412110861820907814270238959574255302655 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5429997365180747761253587884475045359701117077956995150849468507811295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH3) = N3.frac (-5429997365180747761253587884475045359701117077956995150849468507811295) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5429997365180747761253587884475045359701117077956995150849468507811295 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19104490886477539079962875310809539327395968485466526555156269805832592037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH3)) = N3.frac (19104490886477539079962875310809539327395968485466526555156269805832592037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19104490886477539079962875310809539327395968485466526555156269805832592037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19104490886477539079962875310809539327395968485466526555156269805832592037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH3)) = q11EdgeS005G027082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P03AtanDown ^ 2) 2 3 q11EdgeS005G027082P03AtanH3 q11EdgeS005G027082P03AtanH2 q11EdgeS005G027082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7b64d6b02586a657 : q11EdgeS005G027082P03AtanH1 = N3.frac (9625483497815792121621837509168180219222607567116033068921951723194121164571666783633665961254587) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P03AtanH1_exact : hsum (-q11EdgeS005G027082P03AtanDown ^ 2) 1 5 = q11EdgeS005G027082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G027082P03AtanDown = N3.frac (24523267217) (549755813888) := by simp only [q11EdgeS005G027082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24523267217 : Int) * (24523267217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (601390634996386925089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P03AtanDown ^ 2) = (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) := pow_two q11EdgeS005G027082P03AtanDown
  have hBridge8 : (q11EdgeS005G027082P03AtanDown ^ 2) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P03AtanDown ^ 2)) = N3.frac (-601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P03AtanH1 = N3.frac (9625483497815792121621837509168180219222607567116033068921951723194121164571666783633665961254587) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7b64d6b02586a657
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P03AtanH2 = N3.frac (19104490886477539079962875310809539327395968485466526555156269805832592037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_581b7a3ff6c6654b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-601390634996386925089 : Int) * (19104490886477539079962875310809539327395968485466526555156269805832592037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-11489261905501414183826829213978735332563227110271420487552405847534238852707572915245016916293 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH2) = N3.frac (-11489261905501414183826829213978735332563227110271420487552405847534238852707572915245016916293) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-11489261905501414183826829213978735332563227110271420487552405847534238852707572915245016916293 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9625483497815792121621837509168180219222607567116033068921951723194121164571666783633665961254587 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH2)) = N3.frac (9625483497815792121621837509168180219222607567116033068921951723194121164571666783633665961254587) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9625483497815792121621837509168180219222607567116033068921951723194121164571666783633665961254587 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9625483497815792121621837509168180219222607567116033068921951723194121164571666783633665961254587 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH2)) = q11EdgeS005G027082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P03AtanDown ^ 2) 1 4 q11EdgeS005G027082P03AtanH2 q11EdgeS005G027082P03AtanH1 q11EdgeS005G027082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8071e56902a19fca : q11EdgeS005G027082P03AtanH0 = N3.frac (8732000218479541027370881981280156550512384351731703336521538319700987371529380956893172234694779509896584641776812882917) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P03AtanH0_exact : hsum (-q11EdgeS005G027082P03AtanDown ^ 2) 0 6 = q11EdgeS005G027082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G027082P03AtanDown = N3.frac (24523267217) (549755813888) := by simp only [q11EdgeS005G027082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24523267217 : Int) * (24523267217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (601390634996386925089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082P03AtanDown ^ 2) = (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) := pow_two q11EdgeS005G027082P03AtanDown
  have hBridge8 : (q11EdgeS005G027082P03AtanDown ^ 2) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082P03AtanDown ^ 2)) = N3.frac (-601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082P03AtanH0 = N3.frac (8732000218479541027370881981280156550512384351731703336521538319700987371529380956893172234694779509896584641776812882917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8071e56902a19fca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082P03AtanH1 = N3.frac (9625483497815792121621837509168180219222607567116033068921951723194121164571666783633665961254587) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7b64d6b02586a657
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-601390634996386925089 : Int) * (9625483497815792121621837509168180219222607567116033068921951723194121164571666783633665961254587 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-5788675632898682744117951327691246902098628886714116562675225624543888517840468294055449988499382608693181353626633243 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH1) = N3.frac (-5788675632898682744117951327691246902098628886714116562675225624543888517840468294055449988499382608693181353626633243) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-5788675632898682744117951327691246902098628886714116562675225624543888517840468294055449988499382608693181353626633243 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8732000218479541027370881981280156550512384351731703336521538319700987371529380956893172234694779509896584641776812882917 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH1)) = N3.frac (8732000218479541027370881981280156550512384351731703336521538319700987371529380956893172234694779509896584641776812882917) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8732000218479541027370881981280156550512384351731703336521538319700987371529380956893172234694779509896584641776812882917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8732000218479541027370881981280156550512384351731703336521538319700987371529380956893172234694779509896584641776812882917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082P03AtanDown ^ 2)) * q11EdgeS005G027082P03AtanH1)) = q11EdgeS005G027082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082P03AtanDown ^ 2) 0 5 q11EdgeS005G027082P03AtanH1 q11EdgeS005G027082P03AtanH0 q11EdgeS005G027082P03AtanH1_exact hBridge33
theorem q11EdgeS005G027082P03AtanP0_exact : (q11EdgeS005G027082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G027082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7397a431696ccb05 : q11EdgeS005G027082P03AtanP1 = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P03AtanP1_exact : (q11EdgeS005G027082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G027082P03AtanP1 = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7397a431696ccb05
  have hBridge2 : q11EdgeS005G027082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082P03AtanDown = N3.frac (24523267217) (549755813888) := by simp only [q11EdgeS005G027082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24523267217 : Int) * (24523267217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (601390634996386925089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P03AtanDown ^ 2) = (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) := pow_two q11EdgeS005G027082P03AtanDown
  have hBridge10 : (q11EdgeS005G027082P03AtanDown ^ 2) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (601390634996386925089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (601390634996386925089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P03AtanP0 * (q11EdgeS005G027082P03AtanDown ^ 2)) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (601390634996386925089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (601390634996386925089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P03AtanP0 * (q11EdgeS005G027082P03AtanDown ^ 2)) = q11EdgeS005G027082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P03AtanDown ^ 2) 0 q11EdgeS005G027082P03AtanP0 q11EdgeS005G027082P03AtanP1 q11EdgeS005G027082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6725f6bdf64e0a33 : q11EdgeS005G027082P03AtanP2 = N3.frac (361670695861357486169955337340312497657921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P03AtanP2_exact : (q11EdgeS005G027082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G027082P03AtanP2 = N3.frac (361670695861357486169955337340312497657921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6725f6bdf64e0a33
  have hBridge2 : q11EdgeS005G027082P03AtanP1 = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7397a431696ccb05
  have hBridge3 : q11EdgeS005G027082P03AtanDown = N3.frac (24523267217) (549755813888) := by simp only [q11EdgeS005G027082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24523267217 : Int) * (24523267217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (601390634996386925089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P03AtanDown ^ 2) = (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) := pow_two q11EdgeS005G027082P03AtanDown
  have hBridge10 : (q11EdgeS005G027082P03AtanDown ^ 2) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (601390634996386925089 : Int) * (601390634996386925089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (361670695861357486169955337340312497657921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P03AtanP1 * (q11EdgeS005G027082P03AtanDown ^ 2)) = N3.frac (361670695861357486169955337340312497657921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (361670695861357486169955337340312497657921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (361670695861357486169955337340312497657921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P03AtanP1 * (q11EdgeS005G027082P03AtanDown ^ 2)) = q11EdgeS005G027082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P03AtanDown ^ 2) 1 q11EdgeS005G027082P03AtanP1 q11EdgeS005G027082P03AtanP2 q11EdgeS005G027082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6903dc53bc826ea0 : q11EdgeS005G027082P03AtanP3 = N3.frac (217505369443646907252492575977047048953598298415647419374479969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P03AtanP3_exact : (q11EdgeS005G027082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G027082P03AtanP3 = N3.frac (217505369443646907252492575977047048953598298415647419374479969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6903dc53bc826ea0
  have hBridge2 : q11EdgeS005G027082P03AtanP2 = N3.frac (361670695861357486169955337340312497657921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6725f6bdf64e0a33
  have hBridge3 : q11EdgeS005G027082P03AtanDown = N3.frac (24523267217) (549755813888) := by simp only [q11EdgeS005G027082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24523267217 : Int) * (24523267217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (601390634996386925089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P03AtanDown ^ 2) = (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) := pow_two q11EdgeS005G027082P03AtanDown
  have hBridge10 : (q11EdgeS005G027082P03AtanDown ^ 2) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (361670695861357486169955337340312497657921 : Int) * (601390634996386925089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (217505369443646907252492575977047048953598298415647419374479969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P03AtanP2 * (q11EdgeS005G027082P03AtanDown ^ 2)) = N3.frac (217505369443646907252492575977047048953598298415647419374479969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217505369443646907252492575977047048953598298415647419374479969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (217505369443646907252492575977047048953598298415647419374479969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P03AtanP2 * (q11EdgeS005G027082P03AtanDown ^ 2)) = q11EdgeS005G027082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P03AtanDown ^ 2) 2 q11EdgeS005G027082P03AtanP2 q11EdgeS005G027082P03AtanP3 q11EdgeS005G027082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d4237b20082b20c8 : q11EdgeS005G027082P03AtanP4 = N3.frac (130805692244838547075017988930685345326604136214664860658551944610926486110334042241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P03AtanP4_exact : (q11EdgeS005G027082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G027082P03AtanP4 = N3.frac (130805692244838547075017988930685345326604136214664860658551944610926486110334042241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d4237b20082b20c8
  have hBridge2 : q11EdgeS005G027082P03AtanP3 = N3.frac (217505369443646907252492575977047048953598298415647419374479969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6903dc53bc826ea0
  have hBridge3 : q11EdgeS005G027082P03AtanDown = N3.frac (24523267217) (549755813888) := by simp only [q11EdgeS005G027082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24523267217 : Int) * (24523267217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (601390634996386925089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P03AtanDown ^ 2) = (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) := pow_two q11EdgeS005G027082P03AtanDown
  have hBridge10 : (q11EdgeS005G027082P03AtanDown ^ 2) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217505369443646907252492575977047048953598298415647419374479969 : Int) * (601390634996386925089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (130805692244838547075017988930685345326604136214664860658551944610926486110334042241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P03AtanP3 * (q11EdgeS005G027082P03AtanDown ^ 2)) = N3.frac (130805692244838547075017988930685345326604136214664860658551944610926486110334042241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130805692244838547075017988930685345326604136214664860658551944610926486110334042241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (130805692244838547075017988930685345326604136214664860658551944610926486110334042241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P03AtanP3 * (q11EdgeS005G027082P03AtanDown ^ 2)) = q11EdgeS005G027082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P03AtanDown ^ 2) 3 q11EdgeS005G027082P03AtanP3 q11EdgeS005G027082P03AtanP4 q11EdgeS005G027082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3a982bff61bd11ab : q11EdgeS005G027082P03AtanP5 = N3.frac (78665318320265418533056647575765390880481608932528872358247040031731182451548469582001175129149828684449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P03AtanP5_exact : (q11EdgeS005G027082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G027082P03AtanP5 = N3.frac (78665318320265418533056647575765390880481608932528872358247040031731182451548469582001175129149828684449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a982bff61bd11ab
  have hBridge2 : q11EdgeS005G027082P03AtanP4 = N3.frac (130805692244838547075017988930685345326604136214664860658551944610926486110334042241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d4237b20082b20c8
  have hBridge3 : q11EdgeS005G027082P03AtanDown = N3.frac (24523267217) (549755813888) := by simp only [q11EdgeS005G027082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24523267217 : Int) * (24523267217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (601390634996386925089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P03AtanDown ^ 2) = (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) := pow_two q11EdgeS005G027082P03AtanDown
  have hBridge10 : (q11EdgeS005G027082P03AtanDown ^ 2) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130805692244838547075017988930685345326604136214664860658551944610926486110334042241 : Int) * (601390634996386925089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (78665318320265418533056647575765390880481608932528872358247040031731182451548469582001175129149828684449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P03AtanP4 * (q11EdgeS005G027082P03AtanDown ^ 2)) = N3.frac (78665318320265418533056647575765390880481608932528872358247040031731182451548469582001175129149828684449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78665318320265418533056647575765390880481608932528872358247040031731182451548469582001175129149828684449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (78665318320265418533056647575765390880481608932528872358247040031731182451548469582001175129149828684449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P03AtanP4 * (q11EdgeS005G027082P03AtanDown ^ 2)) = q11EdgeS005G027082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P03AtanDown ^ 2) 4 q11EdgeS005G027082P03AtanP4 q11EdgeS005G027082P03AtanP5 q11EdgeS005G027082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7600101e64bfeeeb : q11EdgeS005G027082P03AtanP6 = N3.frac (47308585736817329732146926129998057635138276996342834402529101331052532179558930275985818033118447379650350304335269182240961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P03AtanP6_exact : (q11EdgeS005G027082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G027082P03AtanP6 = N3.frac (47308585736817329732146926129998057635138276996342834402529101331052532179558930275985818033118447379650350304335269182240961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7600101e64bfeeeb
  have hBridge2 : q11EdgeS005G027082P03AtanP5 = N3.frac (78665318320265418533056647575765390880481608932528872358247040031731182451548469582001175129149828684449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a982bff61bd11ab
  have hBridge3 : q11EdgeS005G027082P03AtanDown = N3.frac (24523267217) (549755813888) := by simp only [q11EdgeS005G027082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24523267217 : Int) * (24523267217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (601390634996386925089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082P03AtanDown ^ 2) = (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanDown) := pow_two q11EdgeS005G027082P03AtanDown
  have hBridge10 : (q11EdgeS005G027082P03AtanDown ^ 2) = N3.frac (601390634996386925089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78665318320265418533056647575765390880481608932528872358247040031731182451548469582001175129149828684449 : Int) * (601390634996386925089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (47308585736817329732146926129998057635138276996342834402529101331052532179558930275985818033118447379650350304335269182240961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082P03AtanP5 * (q11EdgeS005G027082P03AtanDown ^ 2)) = N3.frac (47308585736817329732146926129998057635138276996342834402529101331052532179558930275985818033118447379650350304335269182240961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47308585736817329732146926129998057635138276996342834402529101331052532179558930275985818033118447379650350304335269182240961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (47308585736817329732146926129998057635138276996342834402529101331052532179558930275985818033118447379650350304335269182240961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082P03AtanP5 * (q11EdgeS005G027082P03AtanDown ^ 2)) = q11EdgeS005G027082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082P03AtanDown ^ 2) 5 q11EdgeS005G027082P03AtanP5 q11EdgeS005G027082P03AtanP6 q11EdgeS005G027082P03AtanP5_exact hBridge19
def q11EdgeS005G027082P03AtanSeries : QI := ⟨((841346868147955859153028728117507304376242903303114936489414640393179090606933903462920788842154471553670688801971474545914060010509856266298760465116622503 : Rat) / (45045 * 2 ^ 507)), ((841346868165121292418651118442026983692636892953735033299752124161298032792668149259989921055379933289665723787467868195412180057770541961734132117090275673 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G027082P03AtanShifted : QI := ⟨((1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G027082P03AtanPositive : QI := ⟨((1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G027082P03AtanValue : QI := ⟨((-378275496663 : Rat) / 549755813888), ((-189137748331 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_9b5d2499faa21b43 : q11EdgeS005G027082P03AtanSeries.lo = N3.frac (841346868147955859153028728117507304376242903303114936489414640393179090606933903462920788842154471553670688801971474545914060010509856266298760465116622503) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63bdcb8c860e8a33 : q11EdgeS005G027082P03AtanSeries.hi = N3.frac (841346868165121292418651118442026983692636892953735033299752124161298032792668149259989921055379933289665723787467868195412180057770541961734132117090275673) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P03AtanSeries_exact : atser q11EdgeS005G027082P03AtanRatio = q11EdgeS005G027082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G027082P03AtanRatio q11EdgeS005G027082P03AtanDown q11EdgeS005G027082P03AtanUp q11EdgeS005G027082P03AtanH0 q11EdgeS005G027082P03AtanP6 q11EdgeS005G027082P03AtanSeries
    q11EdgeS005G027082P03AtanDown_exact q11EdgeS005G027082P03AtanUp_exact q11EdgeS005G027082P03AtanH0_exact q11EdgeS005G027082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P03AtanDown = N3.frac (24523267217) (549755813888) := by simp only [q11EdgeS005G027082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082P03AtanUp = N3.frac (49046534435) (1099511627776) := by simp only [q11EdgeS005G027082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082P03AtanH0 = N3.frac (8732000218479541027370881981280156550512384351731703336521538319700987371529380956893172234694779509896584641776812882917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8071e56902a19fca
  have hBridge7 : q11EdgeS005G027082P03AtanP6 = N3.frac (47308585736817329732146926129998057635138276996342834402529101331052532179558930275985818033118447379650350304335269182240961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7600101e64bfeeeb
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (24523267217 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G027082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24523267217 : Int) * (8732000218479541027370881981280156550512384351731703336521538319700987371529380956893172234694779509896584641776812882917 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (214137174696676166061730849791903670827808159725325877612088159489932488850757467172482420834225116356090241205951004002381725431989 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanH0) = N3.frac (214137174696676166061730849791903670827808159725325877612088159489932488850757467172482420834225116356090241205951004002381725431989) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24523267217 : Int) * (47308585736817329732146926129998057635138276996342834402529101331052532179558930275985818033118447379650350304335269182240961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1160161089682326212137838104591102047077463055526279459796401692560271626503815072356671773728501040903318988540871079713720157485875537 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanP6) = N3.frac (1160161089682326212137838104591102047077463055526279459796401692560271626503815072356671773728501040903318988540871079713720157485875537) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1160161089682326212137838104591102047077463055526279459796401692560271626503815072356671773728501040903318988540871079713720157485875537 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1160161089682326212137838104591102047077463055526279459796401692560271626503815072356671773728501040903318988540871079713720157485875537 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanP6) / (13 : Rat)) = N3.frac (1160161089682326212137838104591102047077463055526279459796401692560271626503815072356671773728501040903318988540871079713720157485875537) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((214137174696676166061730849791903670827808159725325877612088159489932488850757467172482420834225116356090241205951004002381725431989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1160161089682326212137838104591102047077463055526279459796401692560271626503815072356671773728501040903318988540871079713720157485875537 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (841346868147955859153028728117507304376242903303114936489414640393179090606933903462920788842154471553670688801971474545914060010509856266298760465116622503 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanH0) - ((q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanP6) / (13 : Rat))) = N3.frac (841346868147955859153028728117507304376242903303114936489414640393179090606933903462920788842154471553670688801971474545914060010509856266298760465116622503) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((214137174696676166061730849791903670827808159725325877612088159489932488850757467172482420834225116356090241205951004002381725431989 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1160161089682326212137838104591102047077463055526279459796401692560271626503815072356671773728501040903318988540871079713720157485875537 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (841346868147955867192945079616027954491460968119452122736233615190295746995997632905603160513592922985406080740483688005914650598746438682379451842234093913 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanH0) + ((q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanP6) / (13 : Rat))) = N3.frac (841346868147955867192945079616027954491460968119452122736233615190295746995997632905603160513592922985406080740483688005914650598746438682379451842234093913) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((49046534435 : Int) * 549755813888 - (24523267217 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G027082P03AtanUp - q11EdgeS005G027082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((841346868147955867192945079616027954491460968119452122736233615190295746995997632905603160513592922985406080740483688005914650598746438682379451842234093913 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (841346868165121292418651118442026983692636892953735033299752124161298032792668149259989921055379933289665723787467868195412180057770541961734132117090275673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanH0) + ((q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P03AtanUp - q11EdgeS005G027082P03AtanDown)) = N3.frac (841346868165121292418651118442026983692636892953735033299752124161298032792668149259989921055379933289665723787467868195412180057770541961734132117090275673) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G027082P03AtanSeries.lo = N3.frac (841346868147955859153028728117507304376242903303114936489414640393179090606933903462920788842154471553670688801971474545914060010509856266298760465116622503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b5d2499faa21b43
  have hBridge52 : q11EdgeS005G027082P03AtanSeries.hi = N3.frac (841346868165121292418651118442026983692636892953735033299752124161298032792668149259989921055379933289665723787467868195412180057770541961734132117090275673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63bdcb8c860e8a33
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (841346868147955859153028728117507304376242903303114936489414640393179090606933903462920788842154471553670688801971474545914060010509856266298760465116622503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (841346868147955859153028728117507304376242903303114936489414640393179090606933903462920788842154471553670688801971474545914060010509856266298760465116622503 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanH0) - ((q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanP6) / (13 : Rat))) = q11EdgeS005G027082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (841346868165121292418651118442026983692636892953735033299752124161298032792668149259989921055379933289665723787467868195412180057770541961734132117090275673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (841346868165121292418651118442026983692636892953735033299752124161298032792668149259989921055379933289665723787467868195412180057770541961734132117090275673 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanH0) + ((q11EdgeS005G027082P03AtanDown * q11EdgeS005G027082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G027082P03AtanUp - q11EdgeS005G027082P03AtanDown)) = q11EdgeS005G027082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_72b293420a792b2b : q11EdgeS005G027082P03AtanShifted.lo = N3.frac (1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4f22e84bc138140 : q11EdgeS005G027082P03AtanShifted.hi = N3.frac (1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P03AtanShifted_exact : atanS q11EdgeS005G027082P03AtanReduced = q11EdgeS005G027082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G027082P03AtanReduced q11EdgeS005G027082P03AtanRatio q11EdgeS005G027082P03AtanIndex q11EdgeS005G027082P03AtanSeries q11EdgeS005G027082P03AtanShifted
    q11EdgeS005G027082P03AtanIndex_exact q11EdgeS005G027082P03AtanRatio_exact q11EdgeS005G027082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082P03AtanSeries.lo = N3.frac (841346868147955859153028728117507304376242903303114936489414640393179090606933903462920788842154471553670688801971474545914060010509856266298760465116622503) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b5d2499faa21b43
  have hBridge9 : q11EdgeS005G027082P03AtanSeries.hi = N3.frac (841346868165121292418651118442026983692636892953735033299752124161298032792668149259989921055379933289665723787467868195412180057770541961734132117090275673) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_63bdcb8c860e8a33
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (841346868147955859153028728117507304376242903303114936489414640393179090606933903462920788842154471553670688801971474545914060010509856266298760465116622503 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G027082P03AtanSeries.lo) = N3.frac (1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (841346868165121292418651118442026983692636892953735033299752124161298032792668149259989921055379933289665723787467868195412180057770541961734132117090275673 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G027082P03AtanSeries.hi) = N3.frac (1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G027082P03AtanShifted.lo = N3.frac (1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_72b293420a792b2b
  have hBridge21 : q11EdgeS005G027082P03AtanShifted.hi = N3.frac (1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4f22e84bc138140
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G027082P03AtanSeries.lo) = q11EdgeS005G027082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G027082P03AtanSeries.hi) = q11EdgeS005G027082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G027082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1b8833ce29e8205e : q11EdgeS005G027082P03AtanPositive.lo = N3.frac (1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c168f0b1450b642 : q11EdgeS005G027082P03AtanPositive.hi = N3.frac (1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G027082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082P03AtanPositive_exact : atanP q11EdgeS005G027082P03AtanMagnitude = q11EdgeS005G027082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082P03AtanMagnitude q11EdgeS005G027082P03AtanReduced q11EdgeS005G027082P03AtanShifted q11EdgeS005G027082P03AtanPositive
    q11EdgeS005G027082P03AtanReduced_exact q11EdgeS005G027082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P03AtanMagnitude = N3.frac (1857091355860172364441) (2258927801518750000000) := by simp only [q11EdgeS005G027082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2258927801518750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1857091355860172364441 : Int) * 1 ≤ (1 : Int) * 2258927801518750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G027082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P03AtanShifted.lo = N3.frac (1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_72b293420a792b2b
  have hBridge10 : q11EdgeS005G027082P03AtanShifted.hi = N3.frac (1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c4f22e84bc138140
  have hBridge11 : q11EdgeS005G027082P03AtanPositive.lo = N3.frac (1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b8833ce29e8205e
  have hBridge12 : q11EdgeS005G027082P03AtanPositive.hi = N3.frac (1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c168f0b1450b642
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G027082P03AtanShifted.lo = q11EdgeS005G027082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G027082P03AtanShifted.hi = q11EdgeS005G027082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G027082P03AtanValue_exact : atanI q11EdgeS005G027082P03AtanArgument = q11EdgeS005G027082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G027082P03AtanArgument q11EdgeS005G027082P03AtanMagnitude q11EdgeS005G027082P03AtanPositive q11EdgeS005G027082P03AtanValue
    q11EdgeS005G027082P03AtanMagnitude_exact q11EdgeS005G027082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P03AtanArgument = N3.frac (-1857091355860172364441) (2258927801518750000000) := by simp only [q11EdgeS005G027082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2258927801518750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1857091355860172364441 : Int) * 1 < (0 : Int) * 2258927801518750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G027082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082P03AtanPositive.lo = N3.frac (1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b8833ce29e8205e
  have hBridge10 : q11EdgeS005G027082P03AtanPositive.hi = N3.frac (1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c168f0b1450b642
  have hBridge11 : (-q11EdgeS005G027082P03AtanPositive.hi) = N3.frac (-1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-756550993326 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 727860013645122795534158085245020752918503383371011694239052540646872376190706332741161823296238565007313937092351052833267797578191341604295524394746768767389514829135872 rfl
  have hInt14 : (-1238491011177457810352016816489050145018651128761824121056622474267517221519364461175618838530427716509297972610132612165236700869687394024700716118786386744102700714604553 : Int) * 1099511627776 < ((-756550993326 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1072065278501870741266917719120203902984800339334186712038716742506085959491038849445323788383697381756134435545905092169298014447069980784464040122629231232610485170864127 rfl
  have hBridge15 : (rdn (-q11EdgeS005G027082P03AtanPositive.hi)) = N3.frac (-756550993326) 1099511627776 := root129_rdn_cert (-756550993326 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G027082P03AtanPositive.lo) = N3.frac (-1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-756550993324 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 727860858670494402269170220279212723769638211785627989732905279492272374321399261771529856098884072426061621941003779516771295532419869425990806327402110235378492425371647 rfl
  have hInt19 : (-1238491011175820787066675937529785109554856302418573770591017490955719869355444494684340848512423901993463278858508943608772275167102554542349653712143887074660413318055927 : Int) * 1099511627776 ≤ (-756550993324 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1072064433476499134531905584086011932133665510919570416544864003660685961360345920414955755581051874337386750697252365485794516492841452962768758189973889764621507574628352 rfl
  have hBridge20 : (rup (-q11EdgeS005G027082P03AtanPositive.lo)) = N3.frac (-756550993324) 1099511627776 := root129_rup_cert (-756550993324 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G027082P03AtanValue.lo = N3.frac (-378275496663) (549755813888) := by simp only [q11EdgeS005G027082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G027082P03AtanValue.hi = N3.frac (-189137748331) (274877906944) := by simp only [q11EdgeS005G027082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-756550993326 : Int) * 549755813888 = (-378275496663 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G027082P03AtanPositive.hi)) = q11EdgeS005G027082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-756550993324 : Int) * 274877906944 = (-189137748331 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G027082P03AtanPositive.lo)) = q11EdgeS005G027082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G027082P03 : EV := ⟨⟨((191567094555 : Rat) / 1099511627776), ((95783547301 : Rat) / 549755813888)⟩, ⟨((-348348242225 : Rat) / 2199023255552), ((-348348242063 : Rat) / 2199023255552)⟩, ⟨((-378275496663 : Rat) / 549755813888), ((-189137748331 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G027082P03AtU_exact : edge q11EdgeS005G027082P03U q11EdgeS005G027082Y = q11EdgeS005G027082P03 := by
  refine q11Edge082_exact q11EdgeS005G027082P03U q11EdgeS005G027082Y q11EdgeS005G027082P03LogArgument q11EdgeS005G027082P03AtanArgument q11EdgeS005G027082P03LogValue q11EdgeS005G027082P03AtanValue q11EdgeS005G027082P03
    q11EdgeS005G027082P03LogArgument_exact q11EdgeS005G027082P03AtanArgument_exact q11EdgeS005G027082P03LogValue_exact q11EdgeS005G027082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082P03U = N3.frac (-1857091355860172364441) (3426249814061109861250) := by simp only [q11EdgeS005G027082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (3426249814061109861250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-1857091355860172364441 : Int) * 1 < (0 : Int) * 3426249814061109861250 := by decide +kernel
  have hBridge19 : q11EdgeS005G027082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2740999851248887889 ≤ (1807142241215000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G027082P03LogValue.lo = N3.frac (-348348242225) (1099511627776) := by simp only [q11EdgeS005G027082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G027082P03LogValue.hi = N3.frac (-348348242063) (1099511627776) := by simp only [q11EdgeS005G027082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-348348242225 : Int) * (2199023255552 : Int) = (-348348242225 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P03LogValue.lo) = N3.frac (-348348242225) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-348348242063 : Int) * (2199023255552 : Int) = (-348348242063 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P03LogValue.hi) = N3.frac (-348348242063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G027082P03AtanValue.lo = N3.frac (-378275496663) (549755813888) := by simp only [q11EdgeS005G027082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G027082P03AtanValue.hi = N3.frac (-189137748331) (274877906944) := by simp only [q11EdgeS005G027082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-348348242063 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2547371497615 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P03LogValue.hi) - (1 : Rat)) = N3.frac (-2547371497615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3426249814061109861250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1506880604090219294672061202432000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1857091355860172364441 : Int) * (-2547371497615 : Int) * (1506880604090219294672061202432000 : Int) = (946140317677079636507621148461643 : Int) * 3426249814061109861250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P03LogValue.hi) - (1 : Rat))) = N3.frac (946140317677079636507621148461643) (1506880604090219294672061202432000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1807142241215000000 : Int) * (-378275496663 : Int) * (23545009438909676479250956288 : Int) = (-10681212950567048024461640625 : Int) * 2740999851248887889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G027082Y * q11EdgeS005G027082P03AtanValue.lo) = N3.frac (-10681212950567048024461640625) (23545009438909676479250956288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1506880604090219294672061202432000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (23545009438909676479250956288 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1506880604090219294672061202432000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((946140317677079636507621148461643 : Int) * 23545009438909676479250956288 + (-10681212950567048024461640625 : Int) * 1506880604090219294672061202432000) * (1506880604090219294672061202432000 : Int) = (262542688840788562942076148461643 : Int) * 1506880604090219294672061202432000 * 23545009438909676479250956288 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P03AtanValue.lo)) = N3.frac (262542688840788562942076148461643) (1506880604090219294672061202432000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-348348242225 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2547371497777 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P03LogValue.lo) - (1 : Rat)) = N3.frac (-2547371497777) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3426249814061109861250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7534403020451096473360306012160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1857091355860172364441 : Int) * (-2547371497777 : Int) * (7534403020451096473360306012160000 : Int) = (4730701588686246982187453665347657 : Int) * 3426249814061109861250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P03LogValue.lo) - (1 : Rat))) = N3.frac (4730701588686246982187453665347657) (7534403020451096473360306012160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11772504719454838239625478144 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1807142241215000000 : Int) * (-189137748331 : Int) * (11772504719454838239625478144 : Int) = (-5340606475269405713471328125 : Int) * 2740999851248887889 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G027082Y * q11EdgeS005G027082P03AtanValue.hi) = N3.frac (-5340606475269405713471328125) (11772504719454838239625478144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7534403020451096473360306012160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11772504719454838239625478144 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (7534403020451096473360306012160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((4730701588686246982187453665347657 : Int) * 11772504719454838239625478144 + (-5340606475269405713471328125 : Int) * 7534403020451096473360306012160000) * (7534403020451096473360306012160000 : Int) = (1312713444513827325565803665347657 : Int) * 7534403020451096473360306012160000 * 11772504719454838239625478144 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P03AtanValue.hi)) = N3.frac (1312713444513827325565803665347657) (7534403020451096473360306012160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1506880604090219294672061202432000 : Nat) := by decide +kernel
  have hInt79 : (191567094555 : Int) * 1506880604090219294672061202432000 ≤ (262542688840788562942076148461643 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (262542688840788562942076148461643 : Int) * 1099511627776 < ((191567094555 : Int)+1) * 1506880604090219294672061202432000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P03AtanValue.lo))) = N3.frac (191567094555) 1099511627776 := root129_rdn_cert (191567094555 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7534403020451096473360306012160000 : Nat) := by decide +kernel
  have hInt83 : ((191567094602 : Int)-1) * 7534403020451096473360306012160000 < (1312713444513827325565803665347657 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1312713444513827325565803665347657 : Int) * 1099511627776 ≤ (191567094602 : Int) * 7534403020451096473360306012160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P03AtanValue.hi))) = N3.frac (191567094602) 1099511627776 := root129_rup_cert (191567094602 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G027082P03.g.lo = N3.frac (191567094555) (1099511627776) := by simp only [q11EdgeS005G027082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (191567094555 : Int) * 1099511627776 = (191567094555 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P03AtanValue.lo))) = q11EdgeS005G027082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G027082P03.g.hi = N3.frac (95783547301) (549755813888) := by simp only [q11EdgeS005G027082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (191567094602 : Int) * 549755813888 = (95783547301 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082P03AtanValue.hi))) = q11EdgeS005G027082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G027082P03.l.lo = N3.frac (-348348242225) (2199023255552) := by simp only [q11EdgeS005G027082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-348348242225 : Int) * 2199023255552 = (-348348242225 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P03LogValue.lo) = q11EdgeS005G027082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G027082P03.l.hi = N3.frac (-348348242063) (2199023255552) := by simp only [q11EdgeS005G027082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-348348242063 : Int) * 2199023255552 = (-348348242063 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082P03LogValue.hi) = q11EdgeS005G027082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G027082P03.a.lo = N3.frac (-378275496663) (549755813888) := by simp only [q11EdgeS005G027082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-378275496663 : Int) * 549755813888 = (-378275496663 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G027082P03AtanValue.lo = q11EdgeS005G027082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G027082P03.a.hi = N3.frac (-189137748331) (274877906944) := by simp only [q11EdgeS005G027082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-189137748331 : Int) * 274877906944 = (-189137748331 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G027082P03AtanValue.hi = q11EdgeS005G027082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G027082P03_exact : edge (q11EdgeS005G027082X - pinnedEdge 3) q11EdgeS005G027082Y = q11EdgeS005G027082P03 := by
  rw [q11EdgeS005G027082P03U_exact]
  exact q11EdgeS005G027082P03AtU_exact

end Li2Lean.P0.Q11Data
end
