/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G004.Coordinates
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

def q11EdgeS005G004082P01U : Rat := ((259306203657363546767 : Rat) / 266874612228934602500)
def q11EdgeS005G004082P01LogArgument : Rat := ((157884477409843467064255786520089796152289 : Rat) / 71222058652344210483534512221833006250000)
def q11EdgeS005G004082P01AtanArgument : Rat := ((259306203657363546767 : Rat) / 301072699118750000000)
theorem q11EdgeS005G004082P01U_exact : q11EdgeS005G004082X - pinnedEdge 1 = q11EdgeS005G004082P01U := by
  have hBridge1 : q11EdgeS005G004082X = N3.frac (718768366486428045409) (533749224457869205000) := by simp only [q11EdgeS005G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (266874612228934602500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((718768366486428045409 : Int) * 32 - (12 : Int) * 533749224457869205000) * (266874612228934602500 : Int) = (259306203657363546767 : Int) * 533749224457869205000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082X - pinnedEdge 1) = N3.frac (259306203657363546767) (266874612228934602500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G004082P01U = N3.frac (259306203657363546767) (266874612228934602500) := by simp only [q11EdgeS005G004082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (266874612228934602500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (266874612228934602500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (259306203657363546767 : Int) * 266874612228934602500 = (259306203657363546767 : Int) * 266874612228934602500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G004082X - pinnedEdge 1) = q11EdgeS005G004082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G004082P01LogArgument_exact : q11EdgeS005G004082P01U ^ 2 + q11EdgeS005G004082Y ^ 2 = q11EdgeS005G004082P01LogArgument := by
  have hBridge1 : q11EdgeS005G004082P01U = N3.frac (259306203657363546767) (266874612228934602500) := by simp only [q11EdgeS005G004082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (266874612228934602500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (266874612228934602500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71222058652344210483534512221833006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (259306203657363546767 : Int) * (259306203657363546767 : Int) * (71222058652344210483534512221833006250000 : Int) = (67239707255194100037654224020089796152289 : Int) * 266874612228934602500 * 266874612228934602500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P01U * q11EdgeS005G004082P01U) = N3.frac (67239707255194100037654224020089796152289) (71222058652344210483534512221833006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P01U ^ 2) = (q11EdgeS005G004082P01U * q11EdgeS005G004082P01U) := pow_two q11EdgeS005G004082P01U
  have hBridge8 : (q11EdgeS005G004082P01U ^ 2) = N3.frac (67239707255194100037654224020089796152289) (71222058652344210483534512221833006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (120429079647500000 : Int) * (120429079647500000 : Int) * (11395529384375073677365521955493281 : Int) = (14503163224743898724256250000000000 : Int) * 106749844891573841 * 106749844891573841 := by decide +kernel
  have hBridge14 : (q11EdgeS005G004082Y * q11EdgeS005G004082Y) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G004082Y ^ 2) = (q11EdgeS005G004082Y * q11EdgeS005G004082Y) := pow_two q11EdgeS005G004082Y
  have hBridge16 : (q11EdgeS005G004082Y ^ 2) = N3.frac (14503163224743898724256250000000000) (11395529384375073677365521955493281) := hBridge15.trans hBridge14
  have hInt17 : (71222058652344210483534512221833006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11395529384375073677365521955493281 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (71222058652344210483534512221833006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((67239707255194100037654224020089796152289 : Int) * 11395529384375073677365521955493281 + (14503163224743898724256250000000000 : Int) * 71222058652344210483534512221833006250000) * (71222058652344210483534512221833006250000 : Int) = (157884477409843467064255786520089796152289 : Int) * 71222058652344210483534512221833006250000 * 11395529384375073677365521955493281 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G004082P01U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = N3.frac (157884477409843467064255786520089796152289) (71222058652344210483534512221833006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082P01LogArgument = N3.frac (157884477409843467064255786520089796152289) (71222058652344210483534512221833006250000) := by simp only [q11EdgeS005G004082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (71222058652344210483534512221833006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (71222058652344210483534512221833006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (157884477409843467064255786520089796152289 : Int) * 71222058652344210483534512221833006250000 = (157884477409843467064255786520089796152289 : Int) * 71222058652344210483534512221833006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G004082P01U ^ 2) + (q11EdgeS005G004082Y ^ 2)) = q11EdgeS005G004082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G004082P01AtanArgument_exact : q11EdgeS005G004082P01U / q11EdgeS005G004082Y = q11EdgeS005G004082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G004082P01U = N3.frac (259306203657363546767) (266874612228934602500) := by simp only [q11EdgeS005G004082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (266874612228934602500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (301072699118750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (120429079647500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (259306203657363546767 : Int) * 106749844891573841 * (301072699118750000000 : Int) = (259306203657363546767 : Int) * 266874612228934602500 * (120429079647500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P01U / q11EdgeS005G004082Y) = N3.frac (259306203657363546767) (301072699118750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G004082P01AtanArgument = N3.frac (259306203657363546767) (301072699118750000000) := by simp only [q11EdgeS005G004082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (301072699118750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (301072699118750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259306203657363546767 : Int) * 301072699118750000000 = (259306203657363546767 : Int) * 301072699118750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P01U / q11EdgeS005G004082Y) = q11EdgeS005G004082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G004082P01LogK : Int := 1
def q11EdgeS005G004082P01LogDown : Rat := ((609347097101 : Rat) / 549755813888)
def q11EdgeS005G004082P01LogUp : Rat := ((1218694194203 : Rat) / 1099511627776)
def q11EdgeS005G004082P01LogY : Rat := ((59591283213 : Rat) / 1159102910989)
theorem q11EdgeS005G004082P01LogK_exact : logRed q11EdgeS005G004082P01LogArgument = q11EdgeS005G004082P01LogK := by
  have hBridge1 : q11EdgeS005G004082P01LogArgument = N3.frac (157884477409843467064255786520089796152289) (71222058652344210483534512221833006250000) := by simp only [q11EdgeS005G004082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (71222058652344210483534512221833006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (16144218353756221029830222530612879404609 : Int) * 157884477409843467064255786520089796152289 + (-35788371274344074169878616129168036646946 : Int) * 71222058652344210483534512221833006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G004082P01LogArgument.num = (157884477409843467064255786520089796152289 : Int) ∧ q11EdgeS005G004082P01LogArgument.den = (71222058652344210483534512221833006250000 : Nat) := N3.canonical hInt2 (16144218353756221029830222530612879404609) (-35788371274344074169878616129168036646946) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 157884477409843467064255786520089796152289 := by decide +kernel
  have hInt6 : (157884477409843467064255786520089796152289 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 157884477409843467064255786520089796152289 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 71222058652344210483534512221833006250000 := by decide +kernel
  have hInt9 : (71222058652344210483534512221833006250000 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 71222058652344210483534512221833006250000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (71222058652344210483534512221833006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (142444117304688420967069024443666012500000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (157884477409843467064255786520089796152289 : Int) * 1 * (142444117304688420967069024443666012500000 : Int) = (157884477409843467064255786520089796152289 : Int) * 71222058652344210483534512221833006250000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P01LogArgument / pow2z (1 : Int)) = N3.frac (157884477409843467064255786520089796152289) (142444117304688420967069024443666012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (142444117304688420967069024443666012500000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (157884477409843467064255786520089796152289 : Int) * 3 ≤ (4 : Int) * 142444117304688420967069024443666012500000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G004082P01LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (142444117304688420967069024443666012500000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 142444117304688420967069024443666012500000 ≤ (157884477409843467064255786520089796152289 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G004082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 135 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G004082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G004082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 157884477409843467064255786520089796152289 : Int) - (Nat.log2 71222058652344210483534512221833006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G004082P01LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G004082P01LogDown_exact : rdn (q11EdgeS005G004082P01LogArgument / pow2z q11EdgeS005G004082P01LogK) = q11EdgeS005G004082P01LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G004082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P01LogArgument = N3.frac (157884477409843467064255786520089796152289) (71222058652344210483534512221833006250000) := by simp only [q11EdgeS005G004082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71222058652344210483534512221833006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (142444117304688420967069024443666012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (157884477409843467064255786520089796152289 : Int) * 1 * (142444117304688420967069024443666012500000 : Int) = (157884477409843467064255786520089796152289 : Int) * 71222058652344210483534512221833006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P01LogArgument / pow2z q11EdgeS005G004082P01LogK) = N3.frac (157884477409843467064255786520089796152289) (142444117304688420967069024443666012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (142444117304688420967069024443666012500000 : Nat) := by decide +kernel
  have hInt17 : (1218694194202 : Int) * 142444117304688420967069024443666012500000 ≤ (157884477409843467064255786520089796152289 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (157884477409843467064255786520089796152289 : Int) * 1099511627776 < ((1218694194202 : Int)+1) * 142444117304688420967069024443666012500000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G004082P01LogArgument / pow2z q11EdgeS005G004082P01LogK)) = N3.frac (1218694194202) 1099511627776 := root129_rdn_cert (1218694194202 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P01LogDown = N3.frac (609347097101) (549755813888) := by simp only [q11EdgeS005G004082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1218694194202 : Int) * 549755813888 = (609347097101 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G004082P01LogArgument / pow2z q11EdgeS005G004082P01LogK)) = q11EdgeS005G004082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P01LogUp_exact : rup (q11EdgeS005G004082P01LogArgument / pow2z q11EdgeS005G004082P01LogK) = q11EdgeS005G004082P01LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G004082P01LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G004082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G004082P01LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P01LogArgument = N3.frac (157884477409843467064255786520089796152289) (71222058652344210483534512221833006250000) := by simp only [q11EdgeS005G004082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71222058652344210483534512221833006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (142444117304688420967069024443666012500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (157884477409843467064255786520089796152289 : Int) * 1 * (142444117304688420967069024443666012500000 : Int) = (157884477409843467064255786520089796152289 : Int) * 71222058652344210483534512221833006250000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P01LogArgument / pow2z q11EdgeS005G004082P01LogK) = N3.frac (157884477409843467064255786520089796152289) (142444117304688420967069024443666012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (142444117304688420967069024443666012500000 : Nat) := by decide +kernel
  have hInt17 : ((1218694194203 : Int)-1) * 142444117304688420967069024443666012500000 < (157884477409843467064255786520089796152289 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (157884477409843467064255786520089796152289 : Int) * 1099511627776 ≤ (1218694194203 : Int) * 142444117304688420967069024443666012500000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G004082P01LogArgument / pow2z q11EdgeS005G004082P01LogK)) = N3.frac (1218694194203) 1099511627776 := root129_rup_cert (1218694194203 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G004082P01LogUp = N3.frac (1218694194203) (1099511627776) := by simp only [q11EdgeS005G004082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1218694194203 : Int) * 1099511627776 = (1218694194203 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G004082P01LogArgument / pow2z q11EdgeS005G004082P01LogK)) = q11EdgeS005G004082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G004082P01LogY_exact : logCoordinate q11EdgeS005G004082P01LogDown = q11EdgeS005G004082P01LogY := by
  have hBridge1 : q11EdgeS005G004082P01LogDown = N3.frac (609347097101) (549755813888) := by simp only [q11EdgeS005G004082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((609347097101 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (59591283213 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G004082P01LogDown - (1 : Rat)) = N3.frac (59591283213) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((609347097101 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1159102910989 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G004082P01LogDown + (1 : Rat)) = N3.frac (1159102910989) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (59591283213 : Int) * 549755813888 * (1159102910989 : Int) = (59591283213 : Int) * 549755813888 * (1159102910989 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G004082P01LogDown - (1 : Rat)) / (q11EdgeS005G004082P01LogDown + (1 : Rat))) = N3.frac (59591283213) (1159102910989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G004082P01LogDown = ((q11EdgeS005G004082P01LogDown - (1 : Rat)) / (q11EdgeS005G004082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G004082P01LogDown = N3.frac (59591283213) (1159102910989) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G004082P01LogY = N3.frac (59591283213) (1159102910989) := by simp only [q11EdgeS005G004082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59591283213 : Int) * 1159102910989 = (59591283213 : Int) * 1159102910989 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G004082P01LogDown = q11EdgeS005G004082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G004082P01LogH0 : Rat := ((21906502396618471309940216977941988825056210930515085224310829205198412206551257705702070253658250888531705937089747967516 : Rat) / 21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005)
def q11EdgeS005G004082P01LogH1 : Rat := ((16316818198539541588323729548948546710910979372754125552562512856694749735647586820677297333503557 : Rat) / 48872801136151925542422163909163880819879489340605703074831634315577516076729728837593458661663215)
def q11EdgeS005G004082P01LogH2 : Rat := ((2429700953021633965913856220255045173465122482995591151647582011829427936 : Rat) / 12125564984785664406192937988799467982790270727776661563477924214500027805)
def q11EdgeS005G004082P01LogH3 : Rat := ((1808763606490874804580151342213523411076826675925 : Rat) / 12635313624049712922315479522044227248871234954487)
def q11EdgeS005G004082P01LogH4 : Rat := ((1346425020928150727906332 : Rat) / 12091676024368562912623089)
def q11EdgeS005G004082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P01LogP1 : Rat := ((3551121034971975603369 : Rat) / 1343519558263173656958121)
def q11EdgeS005G004082P01LogP2 : Rat := ((12610460605020435176261730900636531604150161 : Rat) / 1805044803435673274616497074577746749838747850641)
def q11EdgeS005G004082P01LogP3 : Rat := ((44781271915173493409582272361520099126313903013693764202453492409 : Rat) / 2425112996957132881238587597759893596558054145555332312695584842900005561)
def q11EdgeS005G004082P01LogP4 : Rat := ((159023716670772359995409994979605150446052914724883561720597175230431777260399036325921 : Rat) / 3258186742410128369494810927277592054658632622707046871655442287705167738448648589172897244110881)
def q11EdgeS005G004082P01LogP5 : Rat := ((564712465329003353566575445159696958704547964710724640501069664543417272321001861443375509684907212909627849 : Rat) / 4377437612901784441759469934563563488848409710498950332772068439949779769146144822182040127189299962862508502575697414601)
def q11EdgeS005G004082P01LogP6 : Rat := ((2005362314340706278324958510332809965541705890944191280869544287255695883662506139286066339729541764355721387036691540601020623281 : Rat) / 5881173048010406795297350072371957127866752204174784937346719808658084315450277512896153020572822889419445382161672709678199480704622733830924721)
theorem q11EdgeS005G004082P01LogH6_exact : hsum (q11EdgeS005G004082P01LogY ^ 2) 6 0 = q11EdgeS005G004082P01LogH6 := by
  have hBridge1 : q11EdgeS005G004082P01LogY = N3.frac (59591283213) (1159102910989) := by simp only [q11EdgeS005G004082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59591283213 : Int) * (59591283213 : Int) * (1343519558263173656958121 : Int) = (3551121034971975603369 : Int) * 1159102910989 * 1159102910989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) = N3.frac (3551121034971975603369) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P01LogY ^ 2) = (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) := pow_two q11EdgeS005G004082P01LogY
  have hBridge8 : (q11EdgeS005G004082P01LogY ^ 2) = N3.frac (3551121034971975603369) (1343519558263173656958121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G004082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G004082P01LogH5_exact : hsum (q11EdgeS005G004082P01LogY ^ 2) 5 1 = q11EdgeS005G004082P01LogH5 := by
  have hBridge1 : q11EdgeS005G004082P01LogY = N3.frac (59591283213) (1159102910989) := by simp only [q11EdgeS005G004082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59591283213 : Int) * (59591283213 : Int) * (1343519558263173656958121 : Int) = (3551121034971975603369 : Int) * 1159102910989 * 1159102910989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) = N3.frac (3551121034971975603369) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P01LogY ^ 2) = (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) := pow_two q11EdgeS005G004082P01LogY
  have hBridge8 : (q11EdgeS005G004082P01LogY ^ 2) = N3.frac (3551121034971975603369) (1343519558263173656958121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3551121034971975603369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1343519558263173656958121 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH6)) = q11EdgeS005G004082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P01LogY ^ 2) 5 0 q11EdgeS005G004082P01LogH6 q11EdgeS005G004082P01LogH5 q11EdgeS005G004082P01LogH6_exact hBridge32
theorem q11EdgeS005G004082P01LogH4_exact : hsum (q11EdgeS005G004082P01LogY ^ 2) 4 2 = q11EdgeS005G004082P01LogH4 := by
  have hBridge1 : q11EdgeS005G004082P01LogY = N3.frac (59591283213) (1159102910989) := by simp only [q11EdgeS005G004082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59591283213 : Int) * (59591283213 : Int) * (1343519558263173656958121 : Int) = (3551121034971975603369 : Int) * 1159102910989 * 1159102910989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) = N3.frac (3551121034971975603369) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P01LogY ^ 2) = (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) := pow_two q11EdgeS005G004082P01LogY
  have hBridge8 : (q11EdgeS005G004082P01LogY ^ 2) = N3.frac (3551121034971975603369) (1343519558263173656958121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P01LogH4 = N3.frac (1346425020928150727906332) (12091676024368562912623089) := by simp only [q11EdgeS005G004082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3551121034971975603369 : Int) * (1 : Int) * (1343519558263173656958121 : Int) = (322829184997452327579 : Int) * 1343519558263173656958121 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH5) = N3.frac (322829184997452327579) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12091676024368562912623089 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1343519558263173656958121 + (322829184997452327579 : Int) * 9) * (12091676024368562912623089 : Int) = (1346425020928150727906332 : Int) * 9 * 1343519558263173656958121 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH5)) = N3.frac (1346425020928150727906332) (12091676024368562912623089) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12091676024368562912623089 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12091676024368562912623089 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1346425020928150727906332 : Int) * 12091676024368562912623089 = (1346425020928150727906332 : Int) * 12091676024368562912623089 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH5)) = q11EdgeS005G004082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P01LogY ^ 2) 4 1 q11EdgeS005G004082P01LogH5 q11EdgeS005G004082P01LogH4 q11EdgeS005G004082P01LogH5_exact hBridge32
theorem q11EdgeS005G004082P01LogH3_exact : hsum (q11EdgeS005G004082P01LogY ^ 2) 3 3 = q11EdgeS005G004082P01LogH3 := by
  have hBridge1 : q11EdgeS005G004082P01LogY = N3.frac (59591283213) (1159102910989) := by simp only [q11EdgeS005G004082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59591283213 : Int) * (59591283213 : Int) * (1343519558263173656958121 : Int) = (3551121034971975603369 : Int) * 1159102910989 * 1159102910989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) = N3.frac (3551121034971975603369) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P01LogY ^ 2) = (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) := pow_two q11EdgeS005G004082P01LogY
  have hBridge8 : (q11EdgeS005G004082P01LogY ^ 2) = N3.frac (3551121034971975603369) (1343519558263173656958121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P01LogH3 = N3.frac (1808763606490874804580151342213523411076826675925) (12635313624049712922315479522044227248871234954487) := by simp only [q11EdgeS005G004082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P01LogH4 = N3.frac (1346425020928150727906332) (12091676024368562912623089) := by simp only [q11EdgeS005G004082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12091676024368562912623089 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1805044803435673274616497074577746749838747850641 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3551121034971975603369 : Int) * (1346425020928150727906332 : Int) * (1805044803435673274616497074577746749838747850641 : Int) = (531257579314504280522038233682380176868403612 : Int) * 1343519558263173656958121 * 12091676024368562912623089 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH4) = N3.frac (531257579314504280522038233682380176868403612) (1805044803435673274616497074577746749838747850641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1805044803435673274616497074577746749838747850641 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12635313624049712922315479522044227248871234954487 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1805044803435673274616497074577746749838747850641 + (531257579314504280522038233682380176868403612 : Int) * 7) * (12635313624049712922315479522044227248871234954487 : Int) = (1808763606490874804580151342213523411076826675925 : Int) * 7 * 1805044803435673274616497074577746749838747850641 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH4)) = N3.frac (1808763606490874804580151342213523411076826675925) (12635313624049712922315479522044227248871234954487) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12635313624049712922315479522044227248871234954487 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12635313624049712922315479522044227248871234954487 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1808763606490874804580151342213523411076826675925 : Int) * 12635313624049712922315479522044227248871234954487 = (1808763606490874804580151342213523411076826675925 : Int) * 12635313624049712922315479522044227248871234954487 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH4)) = q11EdgeS005G004082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P01LogY ^ 2) 3 2 q11EdgeS005G004082P01LogH4 q11EdgeS005G004082P01LogH3 q11EdgeS005G004082P01LogH4_exact hBridge32
theorem q11EdgeS005G004082P01LogH2_exact : hsum (q11EdgeS005G004082P01LogY ^ 2) 2 4 = q11EdgeS005G004082P01LogH2 := by
  have hBridge1 : q11EdgeS005G004082P01LogY = N3.frac (59591283213) (1159102910989) := by simp only [q11EdgeS005G004082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59591283213 : Int) * (59591283213 : Int) * (1343519558263173656958121 : Int) = (3551121034971975603369 : Int) * 1159102910989 * 1159102910989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) = N3.frac (3551121034971975603369) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P01LogY ^ 2) = (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) := pow_two q11EdgeS005G004082P01LogY
  have hBridge8 : (q11EdgeS005G004082P01LogY ^ 2) = N3.frac (3551121034971975603369) (1343519558263173656958121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P01LogH2 = N3.frac (2429700953021633965913856220255045173465122482995591151647582011829427936) (12125564984785664406192937988799467982790270727776661563477924214500027805) := by simp only [q11EdgeS005G004082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P01LogH3 = N3.frac (1808763606490874804580151342213523411076826675925) (12635313624049712922315479522044227248871234954487) := by simp only [q11EdgeS005G004082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12635313624049712922315479522044227248871234954487 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2425112996957132881238587597759893596558054145555332312695584842900005561 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3551121034971975603369 : Int) * (1808763606490874804580151342213523411076826675925 : Int) * (2425112996957132881238587597759893596558054145555332312695584842900005561 : Int) = (917591212900216935053724499030315381413667488051767790399433785884475 : Int) * 1343519558263173656958121 * 12635313624049712922315479522044227248871234954487 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH3) = N3.frac (917591212900216935053724499030315381413667488051767790399433785884475) (2425112996957132881238587597759893596558054145555332312695584842900005561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2425112996957132881238587597759893596558054145555332312695584842900005561 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12125564984785664406192937988799467982790270727776661563477924214500027805 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2425112996957132881238587597759893596558054145555332312695584842900005561 + (917591212900216935053724499030315381413667488051767790399433785884475 : Int) * 5) * (12125564984785664406192937988799467982790270727776661563477924214500027805 : Int) = (2429700953021633965913856220255045173465122482995591151647582011829427936 : Int) * 5 * 2425112996957132881238587597759893596558054145555332312695584842900005561 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH3)) = N3.frac (2429700953021633965913856220255045173465122482995591151647582011829427936) (12125564984785664406192937988799467982790270727776661563477924214500027805) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12125564984785664406192937988799467982790270727776661563477924214500027805 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12125564984785664406192937988799467982790270727776661563477924214500027805 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2429700953021633965913856220255045173465122482995591151647582011829427936 : Int) * 12125564984785664406192937988799467982790270727776661563477924214500027805 = (2429700953021633965913856220255045173465122482995591151647582011829427936 : Int) * 12125564984785664406192937988799467982790270727776661563477924214500027805 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH3)) = q11EdgeS005G004082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P01LogY ^ 2) 2 3 q11EdgeS005G004082P01LogH3 q11EdgeS005G004082P01LogH2 q11EdgeS005G004082P01LogH3_exact hBridge32
theorem q11EdgeS005G004082P01LogH1_exact : hsum (q11EdgeS005G004082P01LogY ^ 2) 1 5 = q11EdgeS005G004082P01LogH1 := by
  have hBridge1 : q11EdgeS005G004082P01LogY = N3.frac (59591283213) (1159102910989) := by simp only [q11EdgeS005G004082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59591283213 : Int) * (59591283213 : Int) * (1343519558263173656958121 : Int) = (3551121034971975603369 : Int) * 1159102910989 * 1159102910989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) = N3.frac (3551121034971975603369) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P01LogY ^ 2) = (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) := pow_two q11EdgeS005G004082P01LogY
  have hBridge8 : (q11EdgeS005G004082P01LogY ^ 2) = N3.frac (3551121034971975603369) (1343519558263173656958121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P01LogH1 = N3.frac (16316818198539541588323729548948546710910979372754125552562512856694749735647586820677297333503557) (48872801136151925542422163909163880819879489340605703074831634315577516076729728837593458661663215) := by simp only [q11EdgeS005G004082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P01LogH2 = N3.frac (2429700953021633965913856220255045173465122482995591151647582011829427936) (12125564984785664406192937988799467982790270727776661563477924214500027805) := by simp only [q11EdgeS005G004082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12125564984785664406192937988799467982790270727776661563477924214500027805 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16290933712050641847474054636387960273293163113535234358277211438525838692243242945864486220554405 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3551121034971975603369 : Int) * (2429700953021633965913856220255045173465122482995591151647582011829427936 : Int) * (16290933712050641847474054636387960273293163113535234358277211438525838692243242945864486220554405 : Int) = (8628162162966580283224970853528812539272086406297064761767139389637014468114624937603704316384 : Int) * 1343519558263173656958121 * 12125564984785664406192937988799467982790270727776661563477924214500027805 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH2) = N3.frac (8628162162966580283224970853528812539272086406297064761767139389637014468114624937603704316384) (16290933712050641847474054636387960273293163113535234358277211438525838692243242945864486220554405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16290933712050641847474054636387960273293163113535234358277211438525838692243242945864486220554405 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (48872801136151925542422163909163880819879489340605703074831634315577516076729728837593458661663215 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16290933712050641847474054636387960273293163113535234358277211438525838692243242945864486220554405 + (8628162162966580283224970853528812539272086406297064761767139389637014468114624937603704316384 : Int) * 3) * (48872801136151925542422163909163880819879489340605703074831634315577516076729728837593458661663215 : Int) = (16316818198539541588323729548948546710910979372754125552562512856694749735647586820677297333503557 : Int) * 3 * 16290933712050641847474054636387960273293163113535234358277211438525838692243242945864486220554405 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH2)) = N3.frac (16316818198539541588323729548948546710910979372754125552562512856694749735647586820677297333503557) (48872801136151925542422163909163880819879489340605703074831634315577516076729728837593458661663215) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48872801136151925542422163909163880819879489340605703074831634315577516076729728837593458661663215 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (48872801136151925542422163909163880819879489340605703074831634315577516076729728837593458661663215 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16316818198539541588323729548948546710910979372754125552562512856694749735647586820677297333503557 : Int) * 48872801136151925542422163909163880819879489340605703074831634315577516076729728837593458661663215 = (16316818198539541588323729548948546710910979372754125552562512856694749735647586820677297333503557 : Int) * 48872801136151925542422163909163880819879489340605703074831634315577516076729728837593458661663215 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH2)) = q11EdgeS005G004082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P01LogY ^ 2) 1 4 q11EdgeS005G004082P01LogH2 q11EdgeS005G004082P01LogH1 q11EdgeS005G004082P01LogH2_exact hBridge32
theorem q11EdgeS005G004082P01LogH0_exact : hsum (q11EdgeS005G004082P01LogY ^ 2) 0 6 = q11EdgeS005G004082P01LogH0 := by
  have hBridge1 : q11EdgeS005G004082P01LogY = N3.frac (59591283213) (1159102910989) := by simp only [q11EdgeS005G004082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (59591283213 : Int) * (59591283213 : Int) * (1343519558263173656958121 : Int) = (3551121034971975603369 : Int) * 1159102910989 * 1159102910989 := by decide +kernel
  have hBridge6 : (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) = N3.frac (3551121034971975603369) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P01LogY ^ 2) = (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) := pow_two q11EdgeS005G004082P01LogY
  have hBridge8 : (q11EdgeS005G004082P01LogY ^ 2) = N3.frac (3551121034971975603369) (1343519558263173656958121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G004082P01LogH0 = N3.frac (21906502396618471309940216977941988825056210930515085224310829205198412206551257705702070253658250888531705937089747967516) (21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005) := by simp only [q11EdgeS005G004082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G004082P01LogH1 = N3.frac (16316818198539541588323729548948546710910979372754125552562512856694749735647586820677297333503557) (48872801136151925542422163909163880819879489340605703074831634315577516076729728837593458661663215) := by simp only [q11EdgeS005G004082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (48872801136151925542422163909163880819879489340605703074831634315577516076729728837593458661663215 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3551121034971975603369 : Int) * (16316818198539541588323729548948546710910979372754125552562512856694749735647586820677297333503557 : Int) * (21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005 : Int) = (19314332109549101142867305124171380814162378020333560450487005449513360820533594791869617711751074219163424211260894511 : Int) * 1343519558263173656958121 * 48872801136151925542422163909163880819879489340605703074831634315577516076729728837593458661663215 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH1) = N3.frac (19314332109549101142867305124171380814162378020333560450487005449513360820533594791869617711751074219163424211260894511) (21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005 + (19314332109549101142867305124171380814162378020333560450487005449513360820533594791869617711751074219163424211260894511 : Int) * 1) * (21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005 : Int) = (21906502396618471309940216977941988825056210930515085224310829205198412206551257705702070253658250888531705937089747967516 : Int) * 1 * 21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH1)) = N3.frac (21906502396618471309940216977941988825056210930515085224310829205198412206551257705702070253658250888531705937089747967516) (21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21906502396618471309940216977941988825056210930515085224310829205198412206551257705702070253658250888531705937089747967516 : Int) * 21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005 = (21906502396618471309940216977941988825056210930515085224310829205198412206551257705702070253658250888531705937089747967516 : Int) * 21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G004082P01LogY ^ 2) * q11EdgeS005G004082P01LogH1)) = q11EdgeS005G004082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G004082P01LogY ^ 2) 0 5 q11EdgeS005G004082P01LogH1 q11EdgeS005G004082P01LogH0 q11EdgeS005G004082P01LogH1_exact hBridge32
theorem q11EdgeS005G004082P01LogP0_exact : (q11EdgeS005G004082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P01LogP0 := by
  have hBridge1 : q11EdgeS005G004082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G004082P01LogP1_exact : (q11EdgeS005G004082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P01LogP1 := by
  have hBridge1 : q11EdgeS005G004082P01LogP1 = N3.frac (3551121034971975603369) (1343519558263173656958121) := by simp only [q11EdgeS005G004082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P01LogY = N3.frac (59591283213) (1159102910989) := by simp only [q11EdgeS005G004082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59591283213 : Int) * (59591283213 : Int) * (1343519558263173656958121 : Int) = (3551121034971975603369 : Int) * 1159102910989 * 1159102910989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) = N3.frac (3551121034971975603369) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P01LogY ^ 2) = (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) := pow_two q11EdgeS005G004082P01LogY
  have hBridge10 : (q11EdgeS005G004082P01LogY ^ 2) = N3.frac (3551121034971975603369) (1343519558263173656958121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3551121034971975603369 : Int) * (1343519558263173656958121 : Int) = (3551121034971975603369 : Int) * 1 * 1343519558263173656958121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P01LogP0 * (q11EdgeS005G004082P01LogY ^ 2)) = N3.frac (3551121034971975603369) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3551121034971975603369 : Int) * 1343519558263173656958121 = (3551121034971975603369 : Int) * 1343519558263173656958121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P01LogP0 * (q11EdgeS005G004082P01LogY ^ 2)) = q11EdgeS005G004082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P01LogY ^ 2) 0 q11EdgeS005G004082P01LogP0 q11EdgeS005G004082P01LogP1 q11EdgeS005G004082P01LogP0_exact hBridge19
theorem q11EdgeS005G004082P01LogP2_exact : (q11EdgeS005G004082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P01LogP2 := by
  have hBridge1 : q11EdgeS005G004082P01LogP2 = N3.frac (12610460605020435176261730900636531604150161) (1805044803435673274616497074577746749838747850641) := by simp only [q11EdgeS005G004082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P01LogP1 = N3.frac (3551121034971975603369) (1343519558263173656958121) := by simp only [q11EdgeS005G004082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P01LogY = N3.frac (59591283213) (1159102910989) := by simp only [q11EdgeS005G004082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59591283213 : Int) * (59591283213 : Int) * (1343519558263173656958121 : Int) = (3551121034971975603369 : Int) * 1159102910989 * 1159102910989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) = N3.frac (3551121034971975603369) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P01LogY ^ 2) = (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) := pow_two q11EdgeS005G004082P01LogY
  have hBridge10 : (q11EdgeS005G004082P01LogY ^ 2) = N3.frac (3551121034971975603369) (1343519558263173656958121) := hBridge9.trans hBridge8
  have hInt11 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1805044803435673274616497074577746749838747850641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3551121034971975603369 : Int) * (3551121034971975603369 : Int) * (1805044803435673274616497074577746749838747850641 : Int) = (12610460605020435176261730900636531604150161 : Int) * 1343519558263173656958121 * 1343519558263173656958121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P01LogP1 * (q11EdgeS005G004082P01LogY ^ 2)) = N3.frac (12610460605020435176261730900636531604150161) (1805044803435673274616497074577746749838747850641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1805044803435673274616497074577746749838747850641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1805044803435673274616497074577746749838747850641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12610460605020435176261730900636531604150161 : Int) * 1805044803435673274616497074577746749838747850641 = (12610460605020435176261730900636531604150161 : Int) * 1805044803435673274616497074577746749838747850641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P01LogP1 * (q11EdgeS005G004082P01LogY ^ 2)) = q11EdgeS005G004082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P01LogY ^ 2) 1 q11EdgeS005G004082P01LogP1 q11EdgeS005G004082P01LogP2 q11EdgeS005G004082P01LogP1_exact hBridge19
theorem q11EdgeS005G004082P01LogP3_exact : (q11EdgeS005G004082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P01LogP3 := by
  have hBridge1 : q11EdgeS005G004082P01LogP3 = N3.frac (44781271915173493409582272361520099126313903013693764202453492409) (2425112996957132881238587597759893596558054145555332312695584842900005561) := by simp only [q11EdgeS005G004082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P01LogP2 = N3.frac (12610460605020435176261730900636531604150161) (1805044803435673274616497074577746749838747850641) := by simp only [q11EdgeS005G004082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P01LogY = N3.frac (59591283213) (1159102910989) := by simp only [q11EdgeS005G004082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59591283213 : Int) * (59591283213 : Int) * (1343519558263173656958121 : Int) = (3551121034971975603369 : Int) * 1159102910989 * 1159102910989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) = N3.frac (3551121034971975603369) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P01LogY ^ 2) = (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) := pow_two q11EdgeS005G004082P01LogY
  have hBridge10 : (q11EdgeS005G004082P01LogY ^ 2) = N3.frac (3551121034971975603369) (1343519558263173656958121) := hBridge9.trans hBridge8
  have hInt11 : (1805044803435673274616497074577746749838747850641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2425112996957132881238587597759893596558054145555332312695584842900005561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12610460605020435176261730900636531604150161 : Int) * (3551121034971975603369 : Int) * (2425112996957132881238587597759893596558054145555332312695584842900005561 : Int) = (44781271915173493409582272361520099126313903013693764202453492409 : Int) * 1805044803435673274616497074577746749838747850641 * 1343519558263173656958121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P01LogP2 * (q11EdgeS005G004082P01LogY ^ 2)) = N3.frac (44781271915173493409582272361520099126313903013693764202453492409) (2425112996957132881238587597759893596558054145555332312695584842900005561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2425112996957132881238587597759893596558054145555332312695584842900005561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2425112996957132881238587597759893596558054145555332312695584842900005561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44781271915173493409582272361520099126313903013693764202453492409 : Int) * 2425112996957132881238587597759893596558054145555332312695584842900005561 = (44781271915173493409582272361520099126313903013693764202453492409 : Int) * 2425112996957132881238587597759893596558054145555332312695584842900005561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P01LogP2 * (q11EdgeS005G004082P01LogY ^ 2)) = q11EdgeS005G004082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P01LogY ^ 2) 2 q11EdgeS005G004082P01LogP2 q11EdgeS005G004082P01LogP3 q11EdgeS005G004082P01LogP2_exact hBridge19
theorem q11EdgeS005G004082P01LogP4_exact : (q11EdgeS005G004082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P01LogP4 := by
  have hBridge1 : q11EdgeS005G004082P01LogP4 = N3.frac (159023716670772359995409994979605150446052914724883561720597175230431777260399036325921) (3258186742410128369494810927277592054658632622707046871655442287705167738448648589172897244110881) := by simp only [q11EdgeS005G004082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P01LogP3 = N3.frac (44781271915173493409582272361520099126313903013693764202453492409) (2425112996957132881238587597759893596558054145555332312695584842900005561) := by simp only [q11EdgeS005G004082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P01LogY = N3.frac (59591283213) (1159102910989) := by simp only [q11EdgeS005G004082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59591283213 : Int) * (59591283213 : Int) * (1343519558263173656958121 : Int) = (3551121034971975603369 : Int) * 1159102910989 * 1159102910989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) = N3.frac (3551121034971975603369) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P01LogY ^ 2) = (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) := pow_two q11EdgeS005G004082P01LogY
  have hBridge10 : (q11EdgeS005G004082P01LogY ^ 2) = N3.frac (3551121034971975603369) (1343519558263173656958121) := hBridge9.trans hBridge8
  have hInt11 : (2425112996957132881238587597759893596558054145555332312695584842900005561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3258186742410128369494810927277592054658632622707046871655442287705167738448648589172897244110881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (44781271915173493409582272361520099126313903013693764202453492409 : Int) * (3551121034971975603369 : Int) * (3258186742410128369494810927277592054658632622707046871655442287705167738448648589172897244110881 : Int) = (159023716670772359995409994979605150446052914724883561720597175230431777260399036325921 : Int) * 2425112996957132881238587597759893596558054145555332312695584842900005561 * 1343519558263173656958121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P01LogP3 * (q11EdgeS005G004082P01LogY ^ 2)) = N3.frac (159023716670772359995409994979605150446052914724883561720597175230431777260399036325921) (3258186742410128369494810927277592054658632622707046871655442287705167738448648589172897244110881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3258186742410128369494810927277592054658632622707046871655442287705167738448648589172897244110881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3258186742410128369494810927277592054658632622707046871655442287705167738448648589172897244110881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (159023716670772359995409994979605150446052914724883561720597175230431777260399036325921 : Int) * 3258186742410128369494810927277592054658632622707046871655442287705167738448648589172897244110881 = (159023716670772359995409994979605150446052914724883561720597175230431777260399036325921 : Int) * 3258186742410128369494810927277592054658632622707046871655442287705167738448648589172897244110881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P01LogP3 * (q11EdgeS005G004082P01LogY ^ 2)) = q11EdgeS005G004082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P01LogY ^ 2) 3 q11EdgeS005G004082P01LogP3 q11EdgeS005G004082P01LogP4 q11EdgeS005G004082P01LogP3_exact hBridge19
theorem q11EdgeS005G004082P01LogP5_exact : (q11EdgeS005G004082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P01LogP5 := by
  have hBridge1 : q11EdgeS005G004082P01LogP5 = N3.frac (564712465329003353566575445159696958704547964710724640501069664543417272321001861443375509684907212909627849) (4377437612901784441759469934563563488848409710498950332772068439949779769146144822182040127189299962862508502575697414601) := by simp only [q11EdgeS005G004082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P01LogP4 = N3.frac (159023716670772359995409994979605150446052914724883561720597175230431777260399036325921) (3258186742410128369494810927277592054658632622707046871655442287705167738448648589172897244110881) := by simp only [q11EdgeS005G004082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P01LogY = N3.frac (59591283213) (1159102910989) := by simp only [q11EdgeS005G004082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59591283213 : Int) * (59591283213 : Int) * (1343519558263173656958121 : Int) = (3551121034971975603369 : Int) * 1159102910989 * 1159102910989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) = N3.frac (3551121034971975603369) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P01LogY ^ 2) = (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) := pow_two q11EdgeS005G004082P01LogY
  have hBridge10 : (q11EdgeS005G004082P01LogY ^ 2) = N3.frac (3551121034971975603369) (1343519558263173656958121) := hBridge9.trans hBridge8
  have hInt11 : (3258186742410128369494810927277592054658632622707046871655442287705167738448648589172897244110881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4377437612901784441759469934563563488848409710498950332772068439949779769146144822182040127189299962862508502575697414601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (159023716670772359995409994979605150446052914724883561720597175230431777260399036325921 : Int) * (3551121034971975603369 : Int) * (4377437612901784441759469934563563488848409710498950332772068439949779769146144822182040127189299962862508502575697414601 : Int) = (564712465329003353566575445159696958704547964710724640501069664543417272321001861443375509684907212909627849 : Int) * 3258186742410128369494810927277592054658632622707046871655442287705167738448648589172897244110881 * 1343519558263173656958121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P01LogP4 * (q11EdgeS005G004082P01LogY ^ 2)) = N3.frac (564712465329003353566575445159696958704547964710724640501069664543417272321001861443375509684907212909627849) (4377437612901784441759469934563563488848409710498950332772068439949779769146144822182040127189299962862508502575697414601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4377437612901784441759469934563563488848409710498950332772068439949779769146144822182040127189299962862508502575697414601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4377437612901784441759469934563563488848409710498950332772068439949779769146144822182040127189299962862508502575697414601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (564712465329003353566575445159696958704547964710724640501069664543417272321001861443375509684907212909627849 : Int) * 4377437612901784441759469934563563488848409710498950332772068439949779769146144822182040127189299962862508502575697414601 = (564712465329003353566575445159696958704547964710724640501069664543417272321001861443375509684907212909627849 : Int) * 4377437612901784441759469934563563488848409710498950332772068439949779769146144822182040127189299962862508502575697414601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P01LogP4 * (q11EdgeS005G004082P01LogY ^ 2)) = q11EdgeS005G004082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P01LogY ^ 2) 4 q11EdgeS005G004082P01LogP4 q11EdgeS005G004082P01LogP5 q11EdgeS005G004082P01LogP4_exact hBridge19
theorem q11EdgeS005G004082P01LogP6_exact : (q11EdgeS005G004082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P01LogP6 := by
  have hBridge1 : q11EdgeS005G004082P01LogP6 = N3.frac (2005362314340706278324958510332809965541705890944191280869544287255695883662506139286066339729541764355721387036691540601020623281) (5881173048010406795297350072371957127866752204174784937346719808658084315450277512896153020572822889419445382161672709678199480704622733830924721) := by simp only [q11EdgeS005G004082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082P01LogP5 = N3.frac (564712465329003353566575445159696958704547964710724640501069664543417272321001861443375509684907212909627849) (4377437612901784441759469934563563488848409710498950332772068439949779769146144822182040127189299962862508502575697414601) := by simp only [q11EdgeS005G004082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P01LogY = N3.frac (59591283213) (1159102910989) := by simp only [q11EdgeS005G004082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (59591283213 : Int) * (59591283213 : Int) * (1343519558263173656958121 : Int) = (3551121034971975603369 : Int) * 1159102910989 * 1159102910989 := by decide +kernel
  have hBridge8 : (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) = N3.frac (3551121034971975603369) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P01LogY ^ 2) = (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) := pow_two q11EdgeS005G004082P01LogY
  have hBridge10 : (q11EdgeS005G004082P01LogY ^ 2) = N3.frac (3551121034971975603369) (1343519558263173656958121) := hBridge9.trans hBridge8
  have hInt11 : (4377437612901784441759469934563563488848409710498950332772068439949779769146144822182040127189299962862508502575697414601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5881173048010406795297350072371957127866752204174784937346719808658084315450277512896153020572822889419445382161672709678199480704622733830924721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (564712465329003353566575445159696958704547964710724640501069664543417272321001861443375509684907212909627849 : Int) * (3551121034971975603369 : Int) * (5881173048010406795297350072371957127866752204174784937346719808658084315450277512896153020572822889419445382161672709678199480704622733830924721 : Int) = (2005362314340706278324958510332809965541705890944191280869544287255695883662506139286066339729541764355721387036691540601020623281 : Int) * 4377437612901784441759469934563563488848409710498950332772068439949779769146144822182040127189299962862508502575697414601 * 1343519558263173656958121 := by decide +kernel
  have hBridge15 : (q11EdgeS005G004082P01LogP5 * (q11EdgeS005G004082P01LogY ^ 2)) = N3.frac (2005362314340706278324958510332809965541705890944191280869544287255695883662506139286066339729541764355721387036691540601020623281) (5881173048010406795297350072371957127866752204174784937346719808658084315450277512896153020572822889419445382161672709678199480704622733830924721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5881173048010406795297350072371957127866752204174784937346719808658084315450277512896153020572822889419445382161672709678199480704622733830924721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5881173048010406795297350072371957127866752204174784937346719808658084315450277512896153020572822889419445382161672709678199480704622733830924721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2005362314340706278324958510332809965541705890944191280869544287255695883662506139286066339729541764355721387036691540601020623281 : Int) * 5881173048010406795297350072371957127866752204174784937346719808658084315450277512896153020572822889419445382161672709678199480704622733830924721 = (2005362314340706278324958510332809965541705890944191280869544287255695883662506139286066339729541764355721387036691540601020623281 : Int) * 5881173048010406795297350072371957127866752204174784937346719808658084315450277512896153020572822889419445382161672709678199480704622733830924721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G004082P01LogP5 * (q11EdgeS005G004082P01LogY ^ 2)) = q11EdgeS005G004082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P01LogY ^ 2) 5 q11EdgeS005G004082P01LogP5 q11EdgeS005G004082P01LogP6 q11EdgeS005G004082P01LogP5_exact hBridge19
def q11EdgeS005G004082P01LogPositive : QI := ⟨((875278355605 : Rat) / 1099511627776), ((875278355607 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G004082P01LogPositive_exact : logPos q11EdgeS005G004082P01LogArgument q11EdgeS005G004082P01LogK = q11EdgeS005G004082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G004082P01LogArgument q11EdgeS005G004082P01LogK q11EdgeS005G004082P01LogDown q11EdgeS005G004082P01LogUp q11EdgeS005G004082P01LogY q11EdgeS005G004082P01LogH0 q11EdgeS005G004082P01LogP6 q11EdgeS005G004082P01LogPositive
    q11EdgeS005G004082P01LogDown_exact q11EdgeS005G004082P01LogUp_exact q11EdgeS005G004082P01LogY_exact q11EdgeS005G004082P01LogH0_exact q11EdgeS005G004082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P01LogDown = N3.frac (609347097101) (549755813888) := by simp only [q11EdgeS005G004082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P01LogUp = N3.frac (1218694194203) (1099511627776) := by simp only [q11EdgeS005G004082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P01LogY = N3.frac (59591283213) (1159102910989) := by simp only [q11EdgeS005G004082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G004082P01LogH0 = N3.frac (21906502396618471309940216977941988825056210930515085224310829205198412206551257705702070253658250888531705937089747967516) (21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005) := by simp only [q11EdgeS005G004082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P01LogP6 = N3.frac (2005362314340706278324958510332809965541705890944191280869544287255695883662506139286066339729541764355721387036691540601020623281) (5881173048010406795297350072371957127866752204174784937346719808658084315450277512896153020572822889419445382161672709678199480704622733830924721) := by simp only [q11EdgeS005G004082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (609347097101 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G004082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1159102910989 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1159102910989 ≤ (59591283213 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G004082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (25369503398935988448979959670551258925886542673913340431725173872882628356933784351790862451499626968035215992531271387954301659751945 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (59591283213 : Int) * (21906502396618471309940216977941988825056210930515085224310829205198412206551257705702070253658250888531705937089747967516 : Int) * (25369503398935988448979959670551258925886542673913340431725173872882628356933784351790862451499626968035215992531271387954301659751945 : Int) = (1305436588523154577337762572031212029958405776204990707570738255909850273658512251941840673486171578012701782227148732131037080108908 : Int) * 1159102910989 * 21887188064508922208797349672817817444242048552494751663860342199748898845730724110910200635946499814312542512878487073005 := by decide +kernel
  have hBridge21 : (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogH0) = N3.frac (1305436588523154577337762572031212029958405776204990707570738255909850273658512251941840673486171578012701782227148732131037080108908) (25369503398935988448979959670551258925886542673913340431725173872882628356933784351790862451499626968035215992531271387954301659751945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (25369503398935988448979959670551258925886542673913340431725173872882628356933784351790862451499626968035215992531271387954301659751945 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (25369503398935988448979959670551258925886542673913340431725173872882628356933784351790862451499626968035215992531271387954301659751945 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1305436588523154577337762572031212029958405776204990707570738255909850273658512251941840673486171578012701782227148732131037080108908 : Int) * (25369503398935988448979959670551258925886542673913340431725173872882628356933784351790862451499626968035215992531271387954301659751945 : Int) = (2610873177046309154675525144062424059916811552409981415141476511819700547317024503883681346972343156025403564454297464262074160217816 : Int) * 1 * 25369503398935988448979959670551258925886542673913340431725173872882628356933784351790862451499626968035215992531271387954301659751945 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogH0)) = N3.frac (2610873177046309154675525144062424059916811552409981415141476511819700547317024503883681346972343156025403564454297464262074160217816) (25369503398935988448979959670551258925886542673913340431725173872882628356933784351790862451499626968035215992531271387954301659751945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (5881173048010406795297350072371957127866752204174784937346719808658084315450277512896153020572822889419445382161672709678199480704622733830924721 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6816884799978912371195225104724125330881460171568125299431612912206134615826620013485817954205544215387209190685488411213480491516956347652452175860822659069 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59591283213 : Int) * (2005362314340706278324958510332809965541705890944191280869544287255695883662506139286066339729541764355721387036691540601020623281 : Int) * (6816884799978912371195225104724125330881460171568125299431612912206134615826620013485817954205544215387209190685488411213480491516956347652452175860822659069 : Int) = (119502113618554159206109805835717065542704566710405794595542242528100399950730703055547204875529397102433501651824672418476708198791852281853 : Int) * 1159102910989 * 5881173048010406795297350072371957127866752204174784937346719808658084315450277512896153020572822889419445382161672709678199480704622733830924721 := by decide +kernel
  have hBridge31 : (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogP6) = N3.frac (119502113618554159206109805835717065542704566710405794595542242528100399950730703055547204875529397102433501651824672418476708198791852281853) (6816884799978912371195225104724125330881460171568125299431612912206134615826620013485817954205544215387209190685488411213480491516956347652452175860822659069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1159102910989 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (59591283213 : Int) * (59591283213 : Int) * (1343519558263173656958121 : Int) = (3551121034971975603369 : Int) * 1159102910989 * 1159102910989 := by decide +kernel
  have hBridge36 : (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) = N3.frac (3551121034971975603369) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G004082P01LogY ^ 2) = (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogY) := pow_two q11EdgeS005G004082P01LogY
  have hBridge38 : (q11EdgeS005G004082P01LogY ^ 2) = N3.frac (3551121034971975603369) (1343519558263173656958121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1343519558263173656958121 - (3551121034971975603369 : Int) * 1) * (1343519558263173656958121 : Int) = (1339968437228201681354752 : Int) * 1 * 1343519558263173656958121 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G004082P01LogY ^ 2)) = N3.frac (1339968437228201681354752) (1343519558263173656958121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6816884799978912371195225104724125330881460171568125299431612912206134615826620013485817954205544215387209190685488411213480491516956347652452175860822659069 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1343519558263173656958121 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6798866764545561447160403809860950931537406312539684622337809673900165591307381223773535175933417498535941043168499323639618948405029585343202662883973398528 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1339968437228201681354752 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (119502113618554159206109805835717065542704566710405794595542242528100399950730703055547204875529397102433501651824672418476708198791852281853 : Int) * 1343519558263173656958121 * (6798866764545561447160403809860950931537406312539684622337809673900165591307381223773535175933417498535941043168499323639618948405029585343202662883973398528 : Int) = (119502113618554159206109805835717065542704566710405794595542242528100399950730703055547204875529397102433501651824672418476708198791852281853 : Int) * 6816884799978912371195225104724125330881460171568125299431612912206134615826620013485817954205544215387209190685488411213480491516956347652452175860822659069 * (1339968437228201681354752 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogP6) / ((1 : Rat) - (q11EdgeS005G004082P01LogY ^ 2))) = N3.frac (119502113618554159206109805835717065542704566710405794595542242528100399950730703055547204875529397102433501651824672418476708198791852281853) (6798866764545561447160403809860950931537406312539684622337809673900165591307381223773535175933417498535941043168499323639618948405029585343202662883973398528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (6798866764545561447160403809860950931537406312539684622337809673900165591307381223773535175933417498535941043168499323639618948405029585343202662883973398528 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3399433382272780723580201904930475465768703156269842311168904836950082795653690611886767587966708749267970521584249661819809474202514792671601331441986699264 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (119502113618554159206109805835717065542704566710405794595542242528100399950730703055547204875529397102433501651824672418476708198791852281853 : Int) * (3399433382272780723580201904930475465768703156269842311168904836950082795653690611886767587966708749267970521584249661819809474202514792671601331441986699264 : Int) = (119502113618554159206109805835717065542704566710405794595542242528100399950730703055547204875529397102433501651824672418476708198791852281853 : Int) * 1 * 6798866764545561447160403809860950931537406312539684622337809673900165591307381223773535175933417498535941043168499323639618948405029585343202662883973398528 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogP6) / ((1 : Rat) - (q11EdgeS005G004082P01LogY ^ 2)))) = N3.frac (119502113618554159206109805835717065542704566710405794595542242528100399950730703055547204875529397102433501651824672418476708198791852281853) (3399433382272780723580201904930475465768703156269842311168904836950082795653690611886767587966708749267970521584249661819809474202514792671601331441986699264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G004082P01LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G004082P01LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G004082P01LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G004082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1218694194203 : Int) * 549755813888 - (609347097101 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G004082P01LogUp - q11EdgeS005G004082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1218694194202 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (609347097101 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1218694194202 : Int) = (1 : Int) * 1099511627776 * (609347097101 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G004082P01LogUp - q11EdgeS005G004082P01LogDown) / q11EdgeS005G004082P01LogDown) = N3.frac (1) (1218694194202) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (25369503398935988448979959670551258925886542673913340431725173872882628356933784351790862451499626968035215992531271387954301659751945 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3399433382272780723580201904930475465768703156269842311168904836950082795653690611886767587966708749267970521584249661819809474202514792671601331441986699264 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((2610873177046309154675525144062424059916811552409981415141476511819700547317024503883681346972343156025403564454297464262074160217816 : Int) * 3399433382272780723580201904930475465768703156269842311168904836950082795653690611886767587966708749267970521584249661819809474202514792671601331441986699264 - (119502113618554159206109805835717065542704566710405794595542242528100399950730703055547204875529397102433501651824672418476708198791852281853 : Int) * 25369503398935988448979959670551258925886542673913340431725173872882628356933784351790862451499626968035215992531271387954301659751945) * (16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320 : Int) = (1749243825423885804197104664574055124786065102024992564762145701655949866288776848145572428633905487092067542588528879091742423457181991128389140957881921551 : Int) * 25369503398935988448979959670551258925886542673913340431725173872882628356933784351790862451499626968035215992531271387954301659751945 * 3399433382272780723580201904930475465768703156269842311168904836950082795653690611886767587966708749267970521584249661819809474202514792671601331441986699264 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogP6) / ((1 : Rat) - (q11EdgeS005G004082P01LogY ^ 2))))) = N3.frac (1749243825423885804197104664574055124786065102024992564762145701655949866288776848145572428633905487092067542588528879091742423457181991128389140957881921551) (16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G004082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1620976153503790246763325645890462620624877527365609317383243959879914663149686151450523179992060064920411358635067778501419770337350269637871423455232000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1749243825423885804197104664574055124786065102024992564762145701655949866288776848145572428633905487092067542588528879091742423457181991128389140957881921551 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320) * (1620976153503790246763325645890462620624877527365609317383243959879914663149686151450523179992060064920411358635067778501419770337350269637871423455232000000000000000000000 : Int) = (1290395941499955123532585350089124438183595680228864054954614347565064658025107059215057416483035724671754759016481584206023523232299376967715350182940583279467624962129119 : Int) * 16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogP6) / ((1 : Rat) - (q11EdgeS005G004082P01LogY ^ 2))))) + ((q11EdgeS005G004082P01LogK : Rat) * L2.lo)) = N3.frac (1290395941499955123532585350089124438183595680228864054954614347565064658025107059215057416483035724671754759016481584206023523232299376967715350182940583279467624962129119) (1620976153503790246763325645890462620624877527365609317383243959879914663149686151450523179992060064920411358635067778501419770337350269637871423455232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (25369503398935988448979959670551258925886542673913340431725173872882628356933784351790862451499626968035215992531271387954301659751945 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (3399433382272780723580201904930475465768703156269842311168904836950082795653690611886767587966708749267970521584249661819809474202514792671601331441986699264 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((2610873177046309154675525144062424059916811552409981415141476511819700547317024503883681346972343156025403564454297464262074160217816 : Int) * 3399433382272780723580201904930475465768703156269842311168904836950082795653690611886767587966708749267970521584249661819809474202514792671601331441986699264 + (119502113618554159206109805835717065542704566710405794595542242528100399950730703055547204875529397102433501651824672418476708198791852281853 : Int) * 25369503398935988448979959670551258925886542673913340431725173872882628356933784351790862451499626968035215992531271387954301659751945) * (16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320 : Int) = (1749243825423886999218240850115647185884123459195647991807812805713895821711202129149571935940936042564116297882499903426758941703906175895471128876404740081 : Int) * 25369503398935988448979959670551258925886542673913340431725173872882628356933784351790862451499626968035215992531271387954301659751945 * 3399433382272780723580201904930475465768703156269842311168904836950082795653690611886767587966708749267970521584249661819809474202514792671601331441986699264 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogP6) / ((1 : Rat) - (q11EdgeS005G004082P01LogY ^ 2))))) = N3.frac (1749243825423886999218240850115647185884123459195647991807812805713895821711202129149571935940936042564116297882499903426758941703906175895471128876404740081) (16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1218694194202 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1749243825423886999218240850115647185884123459195647991807812805713895821711202129149571935940936042564116297882499903426758941703906175895471128876404740081 : Int) * 1218694194202 + (1 : Int) * 16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320) * (16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320 : Int) = (1749243825437834031207257286798629930376208782892071772747456477968919711969627031554634696725378706661501934232440497354978844535082400403778728652070752241 : Int) * 16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320 * 1218694194202 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogP6) / ((1 : Rat) - (q11EdgeS005G004082P01LogY ^ 2))))) + ((q11EdgeS005G004082P01LogUp - q11EdgeS005G004082P01LogDown) / q11EdgeS005G004082P01LogDown)) = N3.frac (1749243825437834031207257286798629930376208782892071772747456477968919711969627031554634696725378706661501934232440497354978844535082400403778728652070752241) (16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G004082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1620976153503790246763325645890462620624877527365609317383243959879914663149686151450523179992060064920411358635067778501419770337350269637871423455232000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1749243825437834031207257286798629930376208782892071772747456477968919711969627031554634696725378706661501934232440497354978844535082400403778728652070752241 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320) * (1620976153503790246763325645890462620624877527365609317383243959879914663149686151450523179992060064920411358635067778501419770337350269637871423455232000000000000000000000 : Int) = (1290395941501285330120104975670478456319433682471117509669785617181603569581035738451833070519533000274941197537270269242642354264653889905689196147868390577494473436365601 : Int) * 16997166911363903617901009524652377328843515781349211555844524184750413978268453059433837939833543746339852607921248309099047371012573963358006657209933496320 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogP6) / ((1 : Rat) - (q11EdgeS005G004082P01LogY ^ 2))))) + ((q11EdgeS005G004082P01LogUp - q11EdgeS005G004082P01LogDown) / q11EdgeS005G004082P01LogDown)) + ((q11EdgeS005G004082P01LogK : Rat) * L2.hi)) = N3.frac (1290395941501285330120104975670478456319433682471117509669785617181603569581035738451833070519533000274941197537270269242642354264653889905689196147868390577494473436365601) (1620976153503790246763325645890462620624877527365609317383243959879914663149686151450523179992060064920411358635067778501419770337350269637871423455232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1620976153503790246763325645890462620624877527365609317383243959879914663149686151450523179992060064920411358635067778501419770337350269637871423455232000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (875278355605 : Int) * 1620976153503790246763325645890462620624877527365609317383243959879914663149686151450523179992060064920411358635067778501419770337350269637871423455232000000000000000000000 ≤ (1290395941499955123532585350089124438183595680228864054954614347565064658025107059215057416483035724671754759016481584206023523232299376967715350182940583279467624962129119 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1290395941499955123532585350089124438183595680228864054954614347565064658025107059215057416483035724671754759016481584206023523232299376967715350182940583279467624962129119 : Int) * 1099511627776 < ((875278355605 : Int)+1) * 1620976153503790246763325645890462620624877527365609317383243959879914663149686151450523179992060064920411358635067778501419770337350269637871423455232000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogP6) / ((1 : Rat) - (q11EdgeS005G004082P01LogY ^ 2))))) + ((q11EdgeS005G004082P01LogK : Rat) * L2.lo))) = N3.frac (875278355605) 1099511627776 := root129_rdn_cert (875278355605 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1620976153503790246763325645890462620624877527365609317383243959879914663149686151450523179992060064920411358635067778501419770337350269637871423455232000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((875278355607 : Int)-1) * 1620976153503790246763325645890462620624877527365609317383243959879914663149686151450523179992060064920411358635067778501419770337350269637871423455232000000000000000000000 < (1290395941501285330120104975670478456319433682471117509669785617181603569581035738451833070519533000274941197537270269242642354264653889905689196147868390577494473436365601 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1290395941501285330120104975670478456319433682471117509669785617181603569581035738451833070519533000274941197537270269242642354264653889905689196147868390577494473436365601 : Int) * 1099511627776 ≤ (875278355607 : Int) * 1620976153503790246763325645890462620624877527365609317383243959879914663149686151450523179992060064920411358635067778501419770337350269637871423455232000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogP6) / ((1 : Rat) - (q11EdgeS005G004082P01LogY ^ 2))))) + ((q11EdgeS005G004082P01LogUp - q11EdgeS005G004082P01LogDown) / q11EdgeS005G004082P01LogDown)) + ((q11EdgeS005G004082P01LogK : Rat) * L2.hi))) = N3.frac (875278355607) 1099511627776 := root129_rup_cert (875278355607 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G004082P01LogPositive.lo = N3.frac (875278355605) (1099511627776) := by simp only [q11EdgeS005G004082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G004082P01LogPositive.hi = N3.frac (875278355607) (1099511627776) := by simp only [q11EdgeS005G004082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (875278355605 : Int) * 1099511627776 = (875278355605 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogP6) / ((1 : Rat) - (q11EdgeS005G004082P01LogY ^ 2))))) + ((q11EdgeS005G004082P01LogK : Rat) * L2.lo))) = q11EdgeS005G004082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (875278355607 : Int) * 1099511627776 = (875278355607 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G004082P01LogY * q11EdgeS005G004082P01LogP6) / ((1 : Rat) - (q11EdgeS005G004082P01LogY ^ 2))))) + ((q11EdgeS005G004082P01LogUp - q11EdgeS005G004082P01LogDown) / q11EdgeS005G004082P01LogDown)) + ((q11EdgeS005G004082P01LogK : Rat) * L2.hi))) = q11EdgeS005G004082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G004082P01LogValue : QI := ⟨((875278355605 : Rat) / 1099511627776), ((875278355607 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G004082P01LogValue_exact : logI q11EdgeS005G004082P01LogArgument = q11EdgeS005G004082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G004082P01LogArgument q11EdgeS005G004082P01LogK q11EdgeS005G004082P01LogPositive q11EdgeS005G004082P01LogValue q11EdgeS005G004082P01LogK_exact q11EdgeS005G004082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P01LogArgument = N3.frac (157884477409843467064255786520089796152289) (71222058652344210483534512221833006250000) := by simp only [q11EdgeS005G004082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (71222058652344210483534512221833006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 71222058652344210483534512221833006250000 < (157884477409843467064255786520089796152289 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G004082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P01LogPositive.lo = N3.frac (875278355605) (1099511627776) := by simp only [q11EdgeS005G004082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G004082P01LogPositive.hi = N3.frac (875278355607) (1099511627776) := by simp only [q11EdgeS005G004082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G004082P01LogValue.lo = N3.frac (875278355605) (1099511627776) := by simp only [q11EdgeS005G004082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G004082P01LogValue.hi = N3.frac (875278355607) (1099511627776) := by simp only [q11EdgeS005G004082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (875278355605 : Int) * 1099511627776 = (875278355605 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G004082P01LogPositive.lo = q11EdgeS005G004082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (875278355607 : Int) * 1099511627776 = (875278355607 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G004082P01LogPositive.hi = q11EdgeS005G004082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G004082P01AtanMagnitude : Rat := ((259306203657363546767 : Rat) / 301072699118750000000)
def q11EdgeS005G004082P01AtanReduced : Rat := ((259306203657363546767 : Rat) / 301072699118750000000)
def q11EdgeS005G004082P01AtanRatio : Rat := ((134006717273204187068 : Rat) / 1982209407447090640301)
def q11EdgeS005G004082P01AtanDown : Rat := ((74332178673 : Rat) / 1099511627776)
def q11EdgeS005G004082P01AtanUp : Rat := ((37166089337 : Rat) / 549755813888)
def q11EdgeS005G004082P01AtanIndex : Nat := 3
theorem q11EdgeS005G004082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G004082P01AtanArgument = q11EdgeS005G004082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G004082P01AtanArgument = N3.frac (259306203657363546767) (301072699118750000000) := by simp only [q11EdgeS005G004082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (301072699118750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 301072699118750000000 ≤ (259306203657363546767 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G004082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P01AtanMagnitude = N3.frac (259306203657363546767) (301072699118750000000) := by simp only [q11EdgeS005G004082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (301072699118750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (301072699118750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (259306203657363546767 : Int) * 301072699118750000000 = (259306203657363546767 : Int) * 301072699118750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P01AtanArgument = q11EdgeS005G004082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082P01AtanMagnitude = q11EdgeS005G004082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G004082P01AtanMagnitude = N3.frac (259306203657363546767) (301072699118750000000) := by simp only [q11EdgeS005G004082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (301072699118750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (259306203657363546767 : Int) * 1 ≤ (1 : Int) * 301072699118750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G004082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082P01AtanReduced = N3.frac (259306203657363546767) (301072699118750000000) := by simp only [q11EdgeS005G004082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (301072699118750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (301072699118750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (259306203657363546767 : Int) * 301072699118750000000 = (259306203657363546767 : Int) * 301072699118750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G004082P01AtanMagnitude = q11EdgeS005G004082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G004082P01AtanIndex_exact : atIdx q11EdgeS005G004082P01AtanReduced = q11EdgeS005G004082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G004082P01AtanReduced = N3.frac (259306203657363546767) (301072699118750000000) := by simp only [q11EdgeS005G004082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (301072699118750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 301072699118750000000 ≤ (259306203657363546767 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (301072699118750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 301072699118750000000 ≤ (259306203657363546767 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (301072699118750000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 301072699118750000000 ≤ (259306203657363546767 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G004082P01AtanIndex]
theorem q11EdgeS005G004082P01AtanRatio_exact : (q11EdgeS005G004082P01AtanReduced - (q11EdgeS005G004082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082P01AtanReduced * ((q11EdgeS005G004082P01AtanIndex : Rat) / 4)) = q11EdgeS005G004082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G004082P01AtanReduced = N3.frac (259306203657363546767) (301072699118750000000) := by simp only [q11EdgeS005G004082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G004082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G004082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G004082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G004082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (301072699118750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (301072699118750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((259306203657363546767 : Int) * 4 - (3 : Int) * 301072699118750000000) * (301072699118750000000 : Int) = (33501679318301046767 : Int) * 301072699118750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G004082P01AtanReduced - ((q11EdgeS005G004082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (33501679318301046767) (301072699118750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (301072699118750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1204290796475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (259306203657363546767 : Int) * (3 : Int) * (1204290796475000000000 : Int) = (777918610972090640301 : Int) * 301072699118750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G004082P01AtanReduced * ((q11EdgeS005G004082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (777918610972090640301) (1204290796475000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1204290796475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1204290796475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1204290796475000000000 + (777918610972090640301 : Int) * 1) * (1204290796475000000000 : Int) = (1982209407447090640301 : Int) * 1 * 1204290796475000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G004082P01AtanReduced * ((q11EdgeS005G004082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1982209407447090640301) (1204290796475000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (301072699118750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1204290796475000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1982209407447090640301 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1982209407447090640301 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (33501679318301046767 : Int) * 1204290796475000000000 * (1982209407447090640301 : Int) = (134006717273204187068 : Int) * 301072699118750000000 * (1982209407447090640301 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G004082P01AtanReduced - ((q11EdgeS005G004082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P01AtanReduced * ((q11EdgeS005G004082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (134006717273204187068) (1982209407447090640301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G004082P01AtanRatio = N3.frac (134006717273204187068) (1982209407447090640301) := by simp only [q11EdgeS005G004082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1982209407447090640301 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1982209407447090640301 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (134006717273204187068 : Int) * 1982209407447090640301 = (134006717273204187068 : Int) * 1982209407447090640301 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082P01AtanReduced - ((q11EdgeS005G004082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082P01AtanReduced * ((q11EdgeS005G004082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082P01AtanDown_exact : rdn q11EdgeS005G004082P01AtanRatio = q11EdgeS005G004082P01AtanDown := by
  have hBridge1 : q11EdgeS005G004082P01AtanRatio = N3.frac (134006717273204187068) (1982209407447090640301) := by simp only [q11EdgeS005G004082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1982209407447090640301 : Nat) := by decide +kernel
  have hInt3 : (74332178673 : Int) * 1982209407447090640301 ≤ (134006717273204187068 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (134006717273204187068 : Int) * 1099511627776 < ((74332178673 : Int)+1) * 1982209407447090640301 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G004082P01AtanRatio) = N3.frac (74332178673) 1099511627776 := root129_rdn_cert (74332178673 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P01AtanDown = N3.frac (74332178673) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (74332178673 : Int) * 1099511627776 = (74332178673 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G004082P01AtanRatio) = q11EdgeS005G004082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G004082P01AtanUp_exact : rup q11EdgeS005G004082P01AtanRatio = q11EdgeS005G004082P01AtanUp := by
  have hBridge1 : q11EdgeS005G004082P01AtanRatio = N3.frac (134006717273204187068) (1982209407447090640301) := by simp only [q11EdgeS005G004082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1982209407447090640301 : Nat) := by decide +kernel
  have hInt3 : ((74332178674 : Int)-1) * 1982209407447090640301 < (134006717273204187068 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (134006717273204187068 : Int) * 1099511627776 ≤ (74332178674 : Int) * 1982209407447090640301 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G004082P01AtanRatio) = N3.frac (74332178674) 1099511627776 := root129_rup_cert (74332178674 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G004082P01AtanUp = N3.frac (37166089337) (549755813888) := by simp only [q11EdgeS005G004082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (74332178674 : Int) * 549755813888 = (37166089337 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G004082P01AtanRatio) = q11EdgeS005G004082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G004082P01AtanH0 : Rat := ((992655764305608106419014536534017909318387086874099618734631851353490649786685513031926871760544411458060503092518208995517 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G004082P01AtanH1 : Rat := ((820107250597878366894729062883813832653427977686974125857644000010954921844562672476926882466484201 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G004082P01AtanH2 : Rat := ((135604661140328354659667503843496196379961410021415214169781318179256860157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G004082P01AtanH3 : Rat := ((16019583637810570442354881863470709371646352368711 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G004082P01AtanH4 : Rat := ((13248456560684447757399575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G004082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082P01AtanP1 : Rat := ((5525272786274796040929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G004082P01AtanP2 : Rat := ((30528639362748847969366604580498252643183041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G004082P01AtanP3 : Rat := ((168679060272993741069825274850387605660440181562571335367474685089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G004082P01AtanP4 : Rat := ((931997821340778386232078962890201393581995478805154987698411730914294446773088230007681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G004082P01AtanP5 : Rat := ((5149542199121602160964002340940082606797010332900973517553433434259667246662888105824963365498184874060375649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G004082P01AtanP6 : Rat := ((28452625374580255333608626115308850917304082570892581674479370889211017889347301518805653901427716133337995691484291811259718937921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G004082P01AtanH6_exact : hsum (-q11EdgeS005G004082P01AtanDown ^ 2) 6 0 = q11EdgeS005G004082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G004082P01AtanDown = N3.frac (74332178673) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74332178673 : Int) * (74332178673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5525272786274796040929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P01AtanDown ^ 2) = (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) := pow_two q11EdgeS005G004082P01AtanDown
  have hBridge8 : (q11EdgeS005G004082P01AtanDown ^ 2) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P01AtanDown ^ 2)) = N3.frac (-5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G004082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G004082P01AtanH5_exact : hsum (-q11EdgeS005G004082P01AtanDown ^ 2) 5 1 = q11EdgeS005G004082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G004082P01AtanDown = N3.frac (74332178673) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74332178673 : Int) * (74332178673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5525272786274796040929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P01AtanDown ^ 2) = (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) := pow_two q11EdgeS005G004082P01AtanDown
  have hBridge8 : (q11EdgeS005G004082P01AtanDown ^ 2) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P01AtanDown ^ 2)) = N3.frac (-5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5525272786274796040929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH6)) = q11EdgeS005G004082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P01AtanDown ^ 2) 5 0 q11EdgeS005G004082P01AtanH6 q11EdgeS005G004082P01AtanH5 q11EdgeS005G004082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b5461076aa5fbb3 : q11EdgeS005G004082P01AtanH4 = N3.frac (13248456560684447757399575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P01AtanH4_exact : hsum (-q11EdgeS005G004082P01AtanDown ^ 2) 4 2 = q11EdgeS005G004082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G004082P01AtanDown = N3.frac (74332178673) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74332178673 : Int) * (74332178673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5525272786274796040929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P01AtanDown ^ 2) = (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) := pow_two q11EdgeS005G004082P01AtanDown
  have hBridge8 : (q11EdgeS005G004082P01AtanDown ^ 2) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P01AtanDown ^ 2)) = N3.frac (-5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P01AtanH4 = N3.frac (13248456560684447757399575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4b5461076aa5fbb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5525272786274796040929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5525272786274796040929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH5) = N3.frac (-5525272786274796040929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5525272786274796040929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13248456560684447757399575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH5)) = N3.frac (13248456560684447757399575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13248456560684447757399575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13248456560684447757399575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH5)) = q11EdgeS005G004082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P01AtanDown ^ 2) 4 1 q11EdgeS005G004082P01AtanH5 q11EdgeS005G004082P01AtanH4 q11EdgeS005G004082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_af042e1d757c2437 : q11EdgeS005G004082P01AtanH3 = N3.frac (16019583637810570442354881863470709371646352368711) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P01AtanH3_exact : hsum (-q11EdgeS005G004082P01AtanDown ^ 2) 3 3 = q11EdgeS005G004082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G004082P01AtanDown = N3.frac (74332178673) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74332178673 : Int) * (74332178673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5525272786274796040929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P01AtanDown ^ 2) = (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) := pow_two q11EdgeS005G004082P01AtanDown
  have hBridge8 : (q11EdgeS005G004082P01AtanDown ^ 2) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P01AtanDown ^ 2)) = N3.frac (-5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P01AtanH3 = N3.frac (16019583637810570442354881863470709371646352368711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af042e1d757c2437
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P01AtanH4 = N3.frac (13248456560684447757399575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4b5461076aa5fbb3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5525272786274796040929 : Int) * (13248456560684447757399575 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8133481832765951126521613772629120652700800575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH4) = N3.frac (-8133481832765951126521613772629120652700800575) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8133481832765951126521613772629120652700800575 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16019583637810570442354881863470709371646352368711 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH4)) = N3.frac (16019583637810570442354881863470709371646352368711) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16019583637810570442354881863470709371646352368711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16019583637810570442354881863470709371646352368711 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH4)) = q11EdgeS005G004082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P01AtanDown ^ 2) 3 2 q11EdgeS005G004082P01AtanH4 q11EdgeS005G004082P01AtanH3 q11EdgeS005G004082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_38f38231744d9660 : q11EdgeS005G004082P01AtanH2 = N3.frac (135604661140328354659667503843496196379961410021415214169781318179256860157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P01AtanH2_exact : hsum (-q11EdgeS005G004082P01AtanDown ^ 2) 2 4 = q11EdgeS005G004082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G004082P01AtanDown = N3.frac (74332178673) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74332178673 : Int) * (74332178673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5525272786274796040929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P01AtanDown ^ 2) = (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) := pow_two q11EdgeS005G004082P01AtanDown
  have hBridge8 : (q11EdgeS005G004082P01AtanDown ^ 2) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P01AtanDown ^ 2)) = N3.frac (-5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P01AtanH2 = N3.frac (135604661140328354659667503843496196379961410021415214169781318179256860157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38f38231744d9660
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P01AtanH3 = N3.frac (16019583637810570442354881863470709371646352368711) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af042e1d757c2437
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5525272786274796040929 : Int) * (16019583637810570442354881863470709371646352368711 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-88512569521447743649280742741705867750970007601489121116471864054972519 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH3) = N3.frac (-88512569521447743649280742741705867750970007601489121116471864054972519) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-88512569521447743649280742741705867750970007601489121116471864054972519 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135604661140328354659667503843496196379961410021415214169781318179256860157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH3)) = N3.frac (135604661140328354659667503843496196379961410021415214169781318179256860157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135604661140328354659667503843496196379961410021415214169781318179256860157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135604661140328354659667503843496196379961410021415214169781318179256860157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH3)) = q11EdgeS005G004082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P01AtanDown ^ 2) 2 3 q11EdgeS005G004082P01AtanH3 q11EdgeS005G004082P01AtanH2 q11EdgeS005G004082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3ec1d3f218354456 : q11EdgeS005G004082P01AtanH1 = N3.frac (820107250597878366894729062883813832653427977686974125857644000010954921844562672476926882466484201) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P01AtanH1_exact : hsum (-q11EdgeS005G004082P01AtanDown ^ 2) 1 5 = q11EdgeS005G004082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G004082P01AtanDown = N3.frac (74332178673) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74332178673 : Int) * (74332178673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5525272786274796040929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P01AtanDown ^ 2) = (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) := pow_two q11EdgeS005G004082P01AtanDown
  have hBridge8 : (q11EdgeS005G004082P01AtanDown ^ 2) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P01AtanDown ^ 2)) = N3.frac (-5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P01AtanH1 = N3.frac (820107250597878366894729062883813832653427977686974125857644000010954921844562672476926882466484201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ec1d3f218354456
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P01AtanH2 = N3.frac (135604661140328354659667503843496196379961410021415214169781318179256860157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_38f38231744d9660
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5525272786274796040929 : Int) * (135604661140328354659667503843496196379961410021415214169781318179256860157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-749252743890671609118097997154577156204421140112396857322339666866557526994646427304507001365853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH2) = N3.frac (-749252743890671609118097997154577156204421140112396857322339666866557526994646427304507001365853) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-749252743890671609118097997154577156204421140112396857322339666866557526994646427304507001365853 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820107250597878366894729062883813832653427977686974125857644000010954921844562672476926882466484201 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH2)) = N3.frac (820107250597878366894729062883813832653427977686974125857644000010954921844562672476926882466484201) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820107250597878366894729062883813832653427977686974125857644000010954921844562672476926882466484201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820107250597878366894729062883813832653427977686974125857644000010954921844562672476926882466484201 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH2)) = q11EdgeS005G004082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P01AtanDown ^ 2) 1 4 q11EdgeS005G004082P01AtanH2 q11EdgeS005G004082P01AtanH1 q11EdgeS005G004082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d9a9989729e267ae : q11EdgeS005G004082P01AtanH0 = N3.frac (992655764305608106419014536534017909318387086874099618734631851353490649786685513031926871760544411458060503092518208995517) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P01AtanH0_exact : hsum (-q11EdgeS005G004082P01AtanDown ^ 2) 0 6 = q11EdgeS005G004082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G004082P01AtanDown = N3.frac (74332178673) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74332178673 : Int) * (74332178673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5525272786274796040929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082P01AtanDown ^ 2) = (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) := pow_two q11EdgeS005G004082P01AtanDown
  have hBridge8 : (q11EdgeS005G004082P01AtanDown ^ 2) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082P01AtanDown ^ 2)) = N3.frac (-5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082P01AtanH0 = N3.frac (992655764305608106419014536534017909318387086874099618734631851353490649786685513031926871760544411458060503092518208995517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9a9989729e267ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G004082P01AtanH1 = N3.frac (820107250597878366894729062883813832653427977686974125857644000010954921844562672476926882466484201) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ec1d3f218354456
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5525272786274796040929 : Int) * (820107250597878366894729062883813832653427977686974125857644000010954921844562672476926882466484201 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1510438757851700598514344687141662298549643365151433705172000914658684689798346900486589252308653644762218116989575954243 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH1) = N3.frac (-1510438757851700598514344687141662298549643365151433705172000914658684689798346900486589252308653644762218116989575954243) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1510438757851700598514344687141662298549643365151433705172000914658684689798346900486589252308653644762218116989575954243 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992655764305608106419014536534017909318387086874099618734631851353490649786685513031926871760544411458060503092518208995517 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH1)) = N3.frac (992655764305608106419014536534017909318387086874099618734631851353490649786685513031926871760544411458060503092518208995517) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992655764305608106419014536534017909318387086874099618734631851353490649786685513031926871760544411458060503092518208995517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992655764305608106419014536534017909318387086874099618734631851353490649786685513031926871760544411458060503092518208995517 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G004082P01AtanDown ^ 2)) * q11EdgeS005G004082P01AtanH1)) = q11EdgeS005G004082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G004082P01AtanDown ^ 2) 0 5 q11EdgeS005G004082P01AtanH1 q11EdgeS005G004082P01AtanH0 q11EdgeS005G004082P01AtanH1_exact hBridge33
theorem q11EdgeS005G004082P01AtanP0_exact : (q11EdgeS005G004082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G004082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_81d2adb89527cb3c : q11EdgeS005G004082P01AtanP1 = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P01AtanP1_exact : (q11EdgeS005G004082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G004082P01AtanP1 = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_81d2adb89527cb3c
  have hBridge2 : q11EdgeS005G004082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G004082P01AtanDown = N3.frac (74332178673) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74332178673 : Int) * (74332178673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5525272786274796040929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P01AtanDown ^ 2) = (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) := pow_two q11EdgeS005G004082P01AtanDown
  have hBridge10 : (q11EdgeS005G004082P01AtanDown ^ 2) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5525272786274796040929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5525272786274796040929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P01AtanP0 * (q11EdgeS005G004082P01AtanDown ^ 2)) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5525272786274796040929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5525272786274796040929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P01AtanP0 * (q11EdgeS005G004082P01AtanDown ^ 2)) = q11EdgeS005G004082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P01AtanDown ^ 2) 0 q11EdgeS005G004082P01AtanP0 q11EdgeS005G004082P01AtanP1 q11EdgeS005G004082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_990c78da772f35b9 : q11EdgeS005G004082P01AtanP2 = N3.frac (30528639362748847969366604580498252643183041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P01AtanP2_exact : (q11EdgeS005G004082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G004082P01AtanP2 = N3.frac (30528639362748847969366604580498252643183041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_990c78da772f35b9
  have hBridge2 : q11EdgeS005G004082P01AtanP1 = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_81d2adb89527cb3c
  have hBridge3 : q11EdgeS005G004082P01AtanDown = N3.frac (74332178673) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74332178673 : Int) * (74332178673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5525272786274796040929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P01AtanDown ^ 2) = (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) := pow_two q11EdgeS005G004082P01AtanDown
  have hBridge10 : (q11EdgeS005G004082P01AtanDown ^ 2) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5525272786274796040929 : Int) * (5525272786274796040929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (30528639362748847969366604580498252643183041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P01AtanP1 * (q11EdgeS005G004082P01AtanDown ^ 2)) = N3.frac (30528639362748847969366604580498252643183041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30528639362748847969366604580498252643183041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (30528639362748847969366604580498252643183041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P01AtanP1 * (q11EdgeS005G004082P01AtanDown ^ 2)) = q11EdgeS005G004082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P01AtanDown ^ 2) 1 q11EdgeS005G004082P01AtanP1 q11EdgeS005G004082P01AtanP2 q11EdgeS005G004082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ef69f8a23fa3e827 : q11EdgeS005G004082P01AtanP3 = N3.frac (168679060272993741069825274850387605660440181562571335367474685089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P01AtanP3_exact : (q11EdgeS005G004082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G004082P01AtanP3 = N3.frac (168679060272993741069825274850387605660440181562571335367474685089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef69f8a23fa3e827
  have hBridge2 : q11EdgeS005G004082P01AtanP2 = N3.frac (30528639362748847969366604580498252643183041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_990c78da772f35b9
  have hBridge3 : q11EdgeS005G004082P01AtanDown = N3.frac (74332178673) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74332178673 : Int) * (74332178673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5525272786274796040929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P01AtanDown ^ 2) = (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) := pow_two q11EdgeS005G004082P01AtanDown
  have hBridge10 : (q11EdgeS005G004082P01AtanDown ^ 2) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30528639362748847969366604580498252643183041 : Int) * (5525272786274796040929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (168679060272993741069825274850387605660440181562571335367474685089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P01AtanP2 * (q11EdgeS005G004082P01AtanDown ^ 2)) = N3.frac (168679060272993741069825274850387605660440181562571335367474685089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168679060272993741069825274850387605660440181562571335367474685089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (168679060272993741069825274850387605660440181562571335367474685089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P01AtanP2 * (q11EdgeS005G004082P01AtanDown ^ 2)) = q11EdgeS005G004082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P01AtanDown ^ 2) 2 q11EdgeS005G004082P01AtanP2 q11EdgeS005G004082P01AtanP3 q11EdgeS005G004082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_48524907f97fa388 : q11EdgeS005G004082P01AtanP4 = N3.frac (931997821340778386232078962890201393581995478805154987698411730914294446773088230007681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P01AtanP4_exact : (q11EdgeS005G004082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G004082P01AtanP4 = N3.frac (931997821340778386232078962890201393581995478805154987698411730914294446773088230007681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_48524907f97fa388
  have hBridge2 : q11EdgeS005G004082P01AtanP3 = N3.frac (168679060272993741069825274850387605660440181562571335367474685089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef69f8a23fa3e827
  have hBridge3 : q11EdgeS005G004082P01AtanDown = N3.frac (74332178673) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74332178673 : Int) * (74332178673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5525272786274796040929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P01AtanDown ^ 2) = (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) := pow_two q11EdgeS005G004082P01AtanDown
  have hBridge10 : (q11EdgeS005G004082P01AtanDown ^ 2) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168679060272993741069825274850387605660440181562571335367474685089 : Int) * (5525272786274796040929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (931997821340778386232078962890201393581995478805154987698411730914294446773088230007681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P01AtanP3 * (q11EdgeS005G004082P01AtanDown ^ 2)) = N3.frac (931997821340778386232078962890201393581995478805154987698411730914294446773088230007681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (931997821340778386232078962890201393581995478805154987698411730914294446773088230007681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (931997821340778386232078962890201393581995478805154987698411730914294446773088230007681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P01AtanP3 * (q11EdgeS005G004082P01AtanDown ^ 2)) = q11EdgeS005G004082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P01AtanDown ^ 2) 3 q11EdgeS005G004082P01AtanP3 q11EdgeS005G004082P01AtanP4 q11EdgeS005G004082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ccbf4381470f2f0a : q11EdgeS005G004082P01AtanP5 = N3.frac (5149542199121602160964002340940082606797010332900973517553433434259667246662888105824963365498184874060375649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P01AtanP5_exact : (q11EdgeS005G004082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G004082P01AtanP5 = N3.frac (5149542199121602160964002340940082606797010332900973517553433434259667246662888105824963365498184874060375649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ccbf4381470f2f0a
  have hBridge2 : q11EdgeS005G004082P01AtanP4 = N3.frac (931997821340778386232078962890201393581995478805154987698411730914294446773088230007681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_48524907f97fa388
  have hBridge3 : q11EdgeS005G004082P01AtanDown = N3.frac (74332178673) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74332178673 : Int) * (74332178673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5525272786274796040929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P01AtanDown ^ 2) = (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) := pow_two q11EdgeS005G004082P01AtanDown
  have hBridge10 : (q11EdgeS005G004082P01AtanDown ^ 2) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (931997821340778386232078962890201393581995478805154987698411730914294446773088230007681 : Int) * (5525272786274796040929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5149542199121602160964002340940082606797010332900973517553433434259667246662888105824963365498184874060375649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P01AtanP4 * (q11EdgeS005G004082P01AtanDown ^ 2)) = N3.frac (5149542199121602160964002340940082606797010332900973517553433434259667246662888105824963365498184874060375649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5149542199121602160964002340940082606797010332900973517553433434259667246662888105824963365498184874060375649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5149542199121602160964002340940082606797010332900973517553433434259667246662888105824963365498184874060375649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P01AtanP4 * (q11EdgeS005G004082P01AtanDown ^ 2)) = q11EdgeS005G004082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P01AtanDown ^ 2) 4 q11EdgeS005G004082P01AtanP4 q11EdgeS005G004082P01AtanP5 q11EdgeS005G004082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dcb1ff308ed6701c : q11EdgeS005G004082P01AtanP6 = N3.frac (28452625374580255333608626115308850917304082570892581674479370889211017889347301518805653901427716133337995691484291811259718937921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P01AtanP6_exact : (q11EdgeS005G004082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G004082P01AtanP6 = N3.frac (28452625374580255333608626115308850917304082570892581674479370889211017889347301518805653901427716133337995691484291811259718937921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dcb1ff308ed6701c
  have hBridge2 : q11EdgeS005G004082P01AtanP5 = N3.frac (5149542199121602160964002340940082606797010332900973517553433434259667246662888105824963365498184874060375649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ccbf4381470f2f0a
  have hBridge3 : q11EdgeS005G004082P01AtanDown = N3.frac (74332178673) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74332178673 : Int) * (74332178673 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5525272786274796040929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G004082P01AtanDown ^ 2) = (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanDown) := pow_two q11EdgeS005G004082P01AtanDown
  have hBridge10 : (q11EdgeS005G004082P01AtanDown ^ 2) = N3.frac (5525272786274796040929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5149542199121602160964002340940082606797010332900973517553433434259667246662888105824963365498184874060375649 : Int) * (5525272786274796040929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (28452625374580255333608626115308850917304082570892581674479370889211017889347301518805653901427716133337995691484291811259718937921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G004082P01AtanP5 * (q11EdgeS005G004082P01AtanDown ^ 2)) = N3.frac (28452625374580255333608626115308850917304082570892581674479370889211017889347301518805653901427716133337995691484291811259718937921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28452625374580255333608626115308850917304082570892581674479370889211017889347301518805653901427716133337995691484291811259718937921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (28452625374580255333608626115308850917304082570892581674479370889211017889347301518805653901427716133337995691484291811259718937921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082P01AtanP5 * (q11EdgeS005G004082P01AtanDown ^ 2)) = q11EdgeS005G004082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082P01AtanDown ^ 2) 5 q11EdgeS005G004082P01AtanP5 q11EdgeS005G004082P01AtanP6 q11EdgeS005G004082P01AtanP5_exact hBridge19
def q11EdgeS005G004082P01AtanSeries : QI := ⟨((1159627581539127115540762119155277002290377158647463682706188135275487964597195261234103332886285390238594163166495764315957532393713685994425548769164266804303 : Rat) / (5005 * 2 ^ 520)), ((1159627581554753095543231115882822609958858014045118778202826427473617035767633562677463968210466603909351170396035269661752654659519288432430788642408961436593 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G004082P01AtanShifted : QI := ⟨((1164859162201208595380277699301721727711157388701049556071715278453342872529594515675316690310760680900068886601312362266404815493919526928427703507782648831831854821712293151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1164859162202698804961619266615108879284359813908889167318096566413084244920098203176267737935409142045583728895079794991321827354296150395419427297781083426313415195571557089 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G004082P01AtanPositive : QI := ⟨((1164859162201208595380277699301721727711157388701049556071715278453342872529594515675316690310760680900068886601312362266404815493919526928427703507782648831831854821712293151 : Rat) / (477313995361328125 * 2 ^ 520)), ((1164859162202698804961619266615108879284359813908889167318096566413084244920098203176267737935409142045583728895079794991321827354296150395419427297781083426313415195571557089 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G004082P01AtanValue : QI := ⟨((781756197245 : Rat) / 1099511627776), ((781756197247 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fb1133934773a6b8 : q11EdgeS005G004082P01AtanSeries.lo = N3.frac (1159627581539127115540762119155277002290377158647463682706188135275487964597195261234103332886285390238594163166495764315957532393713685994425548769164266804303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8d8377a70e142dc1 : q11EdgeS005G004082P01AtanSeries.hi = N3.frac (1159627581554753095543231115882822609958858014045118778202826427473617035767633562677463968210466603909351170396035269661752654659519288432430788642408961436593) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P01AtanSeries_exact : atser q11EdgeS005G004082P01AtanRatio = q11EdgeS005G004082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G004082P01AtanRatio q11EdgeS005G004082P01AtanDown q11EdgeS005G004082P01AtanUp q11EdgeS005G004082P01AtanH0 q11EdgeS005G004082P01AtanP6 q11EdgeS005G004082P01AtanSeries
    q11EdgeS005G004082P01AtanDown_exact q11EdgeS005G004082P01AtanUp_exact q11EdgeS005G004082P01AtanH0_exact q11EdgeS005G004082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P01AtanDown = N3.frac (74332178673) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082P01AtanUp = N3.frac (37166089337) (549755813888) := by simp only [q11EdgeS005G004082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G004082P01AtanH0 = N3.frac (992655764305608106419014536534017909318387086874099618734631851353490649786685513031926871760544411458060503092518208995517) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9a9989729e267ae
  have hBridge7 : q11EdgeS005G004082P01AtanP6 = N3.frac (28452625374580255333608626115308850917304082570892581674479370889211017889347301518805653901427716133337995691484291811259718937921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dcb1ff308ed6701c
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (74332178673 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G004082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (74332178673 : Int) * (992655764305608106419014536534017909318387086874099618734631851353490649786685513031926871760544411458060503092518208995517 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (73786265633147837542255386734230905378036260585701545915783832947684443862178776891149858185174745264252181761917332560560725500008941 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanH0) = N3.frac (73786265633147837542255386734230905378036260585701545915783832947684443862178776891149858185174745264252181761917332560560725500008941) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (74332178673 : Int) * (28452625374580255333608626115308850917304082570892581674479370889211017889347301518805653901427716133337995691484291811259718937921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2114945633059233091835757618257191406963367013131932570117646121189468269751162959846266135363524525417604587639114563487428221301305567158833 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanP6) = N3.frac (2114945633059233091835757618257191406963367013131932570117646121189468269751162959846266135363524525417604587639114563487428221301305567158833) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2114945633059233091835757618257191406963367013131932570117646121189468269751162959846266135363524525417604587639114563487428221301305567158833 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2114945633059233091835757618257191406963367013131932570117646121189468269751162959846266135363524525417604587639114563487428221301305567158833 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanP6) / (13 : Rat)) = N3.frac (2114945633059233091835757618257191406963367013131932570117646121189468269751162959846266135363524525417604587639114563487428221301305567158833) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((73786265633147837542255386734230905378036260585701545915783832947684443862178776891149858185174745264252181761917332560560725500008941 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2114945633059233091835757618257191406963367013131932570117646121189468269751162959846266135363524525417604587639114563487428221301305567158833 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1159627581539127115540762119155277002290377158647463682706188135275487964597195261234103332886285390238594163166495764315957532393713685994425548769164266804303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanH0) - ((q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanP6) / (13 : Rat))) = N3.frac (1159627581539127115540762119155277002290377158647463682706188135275487964597195261234103332886285390238594163166495764315957532393713685994425548769164266804303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((73786265633147837542255386734230905378036260585701545915783832947684443862178776891149858185174745264252181761917332560560725500008941 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2114945633059233091835757618257191406963367013131932570117646121189468269751162959846266135363524525417604587639114563487428221301305567158833 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1159627581539128744048899574764757715823743216684847044498788246863566955184708577124671041281764471863518393080380335871490014511927571314155950774450979105713 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanH0) + ((q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanP6) / (13 : Rat))) = N3.frac (1159627581539128744048899574764757715823743216684847044498788246863566955184708577124671041281764471863518393080380335871490014511927571314155950774450979105713) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((37166089337 : Int) * 1099511627776 - (74332178673 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G004082P01AtanUp - q11EdgeS005G004082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1159627581539128744048899574764757715823743216684847044498788246863566955184708577124671041281764471863518393080380335871490014511927571314155950774450979105713 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1159627581554753095543231115882822609958858014045118778202826427473617035767633562677463968210466603909351170396035269661752654659519288432430788642408961436593 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanH0) + ((q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P01AtanUp - q11EdgeS005G004082P01AtanDown)) = N3.frac (1159627581554753095543231115882822609958858014045118778202826427473617035767633562677463968210466603909351170396035269661752654659519288432430788642408961436593) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G004082P01AtanSeries.lo = N3.frac (1159627581539127115540762119155277002290377158647463682706188135275487964597195261234103332886285390238594163166495764315957532393713685994425548769164266804303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb1133934773a6b8
  have hBridge52 : q11EdgeS005G004082P01AtanSeries.hi = N3.frac (1159627581554753095543231115882822609958858014045118778202826427473617035767633562677463968210466603909351170396035269661752654659519288432430788642408961436593) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d8377a70e142dc1
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1159627581539127115540762119155277002290377158647463682706188135275487964597195261234103332886285390238594163166495764315957532393713685994425548769164266804303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1159627581539127115540762119155277002290377158647463682706188135275487964597195261234103332886285390238594163166495764315957532393713685994425548769164266804303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanH0) - ((q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanP6) / (13 : Rat))) = q11EdgeS005G004082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1159627581554753095543231115882822609958858014045118778202826427473617035767633562677463968210466603909351170396035269661752654659519288432430788642408961436593 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1159627581554753095543231115882822609958858014045118778202826427473617035767633562677463968210466603909351170396035269661752654659519288432430788642408961436593 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanH0) + ((q11EdgeS005G004082P01AtanDown * q11EdgeS005G004082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G004082P01AtanUp - q11EdgeS005G004082P01AtanDown)) = q11EdgeS005G004082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_650bef8c2af56467 : q11EdgeS005G004082P01AtanShifted.lo = N3.frac (1164859162201208595380277699301721727711157388701049556071715278453342872529594515675316690310760680900068886601312362266404815493919526928427703507782648831831854821712293151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a4c6d5241c2ced49 : q11EdgeS005G004082P01AtanShifted.hi = N3.frac (1164859162202698804961619266615108879284359813908889167318096566413084244920098203176267737935409142045583728895079794991321827354296150395419427297781083426313415195571557089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P01AtanShifted_exact : atanS q11EdgeS005G004082P01AtanReduced = q11EdgeS005G004082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G004082P01AtanReduced q11EdgeS005G004082P01AtanRatio q11EdgeS005G004082P01AtanIndex q11EdgeS005G004082P01AtanSeries q11EdgeS005G004082P01AtanShifted
    q11EdgeS005G004082P01AtanIndex_exact q11EdgeS005G004082P01AtanRatio_exact q11EdgeS005G004082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082P01AtanSeries.lo = N3.frac (1159627581539127115540762119155277002290377158647463682706188135275487964597195261234103332886285390238594163166495764315957532393713685994425548769164266804303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb1133934773a6b8
  have hBridge9 : q11EdgeS005G004082P01AtanSeries.hi = N3.frac (1159627581554753095543231115882822609958858014045118778202826427473617035767633562677463968210466603909351170396035269661752654659519288432430788642408961436593) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d8377a70e142dc1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1159627581539127115540762119155277002290377158647463682706188135275487964597195261234103332886285390238594163166495764315957532393713685994425548769164266804303 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1164859162201208595380277699301721727711157388701049556071715278453342872529594515675316690310760680900068886601312362266404815493919526928427703507782648831831854821712293151 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G004082P01AtanSeries.lo) = N3.frac (1164859162201208595380277699301721727711157388701049556071715278453342872529594515675316690310760680900068886601312362266404815493919526928427703507782648831831854821712293151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1159627581554753095543231115882822609958858014045118778202826427473617035767633562677463968210466603909351170396035269661752654659519288432430788642408961436593 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1164859162202698804961619266615108879284359813908889167318096566413084244920098203176267737935409142045583728895079794991321827354296150395419427297781083426313415195571557089 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G004082P01AtanSeries.hi) = N3.frac (1164859162202698804961619266615108879284359813908889167318096566413084244920098203176267737935409142045583728895079794991321827354296150395419427297781083426313415195571557089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G004082P01AtanShifted.lo = N3.frac (1164859162201208595380277699301721727711157388701049556071715278453342872529594515675316690310760680900068886601312362266404815493919526928427703507782648831831854821712293151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_650bef8c2af56467
  have hBridge21 : q11EdgeS005G004082P01AtanShifted.hi = N3.frac (1164859162202698804961619266615108879284359813908889167318096566413084244920098203176267737935409142045583728895079794991321827354296150395419427297781083426313415195571557089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4c6d5241c2ced49
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1164859162201208595380277699301721727711157388701049556071715278453342872529594515675316690310760680900068886601312362266404815493919526928427703507782648831831854821712293151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1164859162201208595380277699301721727711157388701049556071715278453342872529594515675316690310760680900068886601312362266404815493919526928427703507782648831831854821712293151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G004082P01AtanSeries.lo) = q11EdgeS005G004082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1164859162202698804961619266615108879284359813908889167318096566413084244920098203176267737935409142045583728895079794991321827354296150395419427297781083426313415195571557089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1164859162202698804961619266615108879284359813908889167318096566413084244920098203176267737935409142045583728895079794991321827354296150395419427297781083426313415195571557089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G004082P01AtanSeries.hi) = q11EdgeS005G004082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G004082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d373f8775687ba04 : q11EdgeS005G004082P01AtanPositive.lo = N3.frac (1164859162201208595380277699301721727711157388701049556071715278453342872529594515675316690310760680900068886601312362266404815493919526928427703507782648831831854821712293151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ac78087d21e58c6 : q11EdgeS005G004082P01AtanPositive.hi = N3.frac (1164859162202698804961619266615108879284359813908889167318096566413084244920098203176267737935409142045583728895079794991321827354296150395419427297781083426313415195571557089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G004082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082P01AtanPositive_exact : atanP q11EdgeS005G004082P01AtanMagnitude = q11EdgeS005G004082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082P01AtanMagnitude q11EdgeS005G004082P01AtanReduced q11EdgeS005G004082P01AtanShifted q11EdgeS005G004082P01AtanPositive
    q11EdgeS005G004082P01AtanReduced_exact q11EdgeS005G004082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P01AtanMagnitude = N3.frac (259306203657363546767) (301072699118750000000) := by simp only [q11EdgeS005G004082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (301072699118750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (259306203657363546767 : Int) * 1 ≤ (1 : Int) * 301072699118750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G004082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P01AtanShifted.lo = N3.frac (1164859162201208595380277699301721727711157388701049556071715278453342872529594515675316690310760680900068886601312362266404815493919526928427703507782648831831854821712293151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_650bef8c2af56467
  have hBridge10 : q11EdgeS005G004082P01AtanShifted.hi = N3.frac (1164859162202698804961619266615108879284359813908889167318096566413084244920098203176267737935409142045583728895079794991321827354296150395419427297781083426313415195571557089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4c6d5241c2ced49
  have hBridge11 : q11EdgeS005G004082P01AtanPositive.lo = N3.frac (1164859162201208595380277699301721727711157388701049556071715278453342872529594515675316690310760680900068886601312362266404815493919526928427703507782648831831854821712293151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d373f8775687ba04
  have hBridge12 : q11EdgeS005G004082P01AtanPositive.hi = N3.frac (1164859162202698804961619266615108879284359813908889167318096566413084244920098203176267737935409142045583728895079794991321827354296150395419427297781083426313415195571557089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ac78087d21e58c6
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1164859162201208595380277699301721727711157388701049556071715278453342872529594515675316690310760680900068886601312362266404815493919526928427703507782648831831854821712293151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1164859162201208595380277699301721727711157388701049556071715278453342872529594515675316690310760680900068886601312362266404815493919526928427703507782648831831854821712293151 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G004082P01AtanShifted.lo = q11EdgeS005G004082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (1164859162202698804961619266615108879284359813908889167318096566413084244920098203176267737935409142045583728895079794991321827354296150395419427297781083426313415195571557089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1164859162202698804961619266615108879284359813908889167318096566413084244920098203176267737935409142045583728895079794991321827354296150395419427297781083426313415195571557089 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G004082P01AtanShifted.hi = q11EdgeS005G004082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G004082P01AtanValue_exact : atanI q11EdgeS005G004082P01AtanArgument = q11EdgeS005G004082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G004082P01AtanArgument q11EdgeS005G004082P01AtanMagnitude q11EdgeS005G004082P01AtanPositive q11EdgeS005G004082P01AtanValue
    q11EdgeS005G004082P01AtanMagnitude_exact q11EdgeS005G004082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P01AtanArgument = N3.frac (259306203657363546767) (301072699118750000000) := by simp only [q11EdgeS005G004082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (301072699118750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 301072699118750000000 ≤ (259306203657363546767 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G004082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082P01AtanPositive.lo = N3.frac (1164859162201208595380277699301721727711157388701049556071715278453342872529594515675316690310760680900068886601312362266404815493919526928427703507782648831831854821712293151) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d373f8775687ba04
  have hBridge10 : q11EdgeS005G004082P01AtanPositive.hi = N3.frac (1164859162202698804961619266615108879284359813908889167318096566413084244920098203176267737935409142045583728895079794991321827354296150395419427297781083426313415195571557089) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ac78087d21e58c6
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (781756197245 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1164859162201208595380277699301721727711157388701049556071715278453342872529594515675316690310760680900068886601312362266404815493919526928427703507782648831831854821712293151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1581911467720282056076759418247674049460281705580878645866001775508402363146986808292448549355523341874746536326399406502258646583803998593808165950633018950197710005706162176 rfl
  have hInt13 : (1164859162201208595380277699301721727711157388701049556071715278453342872529594515675316690310760680900068886601312362266404815493919526928427703507782648831831854821712293151 : Int) * 1099511627776 < ((781756197245 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 56420531531736949864842025014539326224147638463675281270385554223712601953552806426628131853591688779272249079444409037854590317411640629382762107849669049802289994293837823 rfl
  have hBridge14 : (rdn q11EdgeS005G004082P01AtanPositive.lo) = N3.frac (781756197245) 1099511627776 := root129_rdn_cert (781756197245 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((781756197247 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1164859162202698804961619266615108879284359813908889167318096566413084244920098203176267737935409142045583728895079794991321827354296150395419427297781083426313415195571557089 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1582082230976521204728540117321298435198478439376050832892240758831181166747559115443099642024922163208887285870630536078744714293299189631980047362441244428616121613302104063 rfl
  have hInt17 : (1164859162202698804961619266615108879284359813908889167318096566413084244920098203176267737935409142045583728895079794991321827354296150395419427297781083426313415195571557089 : Int) * 1099511627776 ≤ (781756197247 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 56249768275497801213061325940914940485950904668503094244146570900933798352980499275977039184192867445131499535213279461368522607916449591210880696041443571383878386697895936 rfl
  have hBridge18 : (rup q11EdgeS005G004082P01AtanPositive.hi) = N3.frac (781756197247) 1099511627776 := root129_rup_cert (781756197247 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G004082P01AtanValue.lo = N3.frac (781756197245) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G004082P01AtanValue.hi = N3.frac (781756197247) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (781756197245 : Int) * 1099511627776 = (781756197245 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G004082P01AtanPositive.lo) = q11EdgeS005G004082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (781756197247 : Int) * 1099511627776 = (781756197247 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G004082P01AtanPositive.hi) = q11EdgeS005G004082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G004082P01 : EV := ⟨⟨((119415285547 : Rat) / 549755813888), ((238830571099 : Rat) / 1099511627776)⟩, ⟨((875278355605 : Rat) / 2199023255552), ((875278355607 : Rat) / 2199023255552)⟩, ⟨((781756197245 : Rat) / 1099511627776), ((781756197247 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G004082P01AtU_exact : edge q11EdgeS005G004082P01U q11EdgeS005G004082Y = q11EdgeS005G004082P01 := by
  refine q11Edge082_exact q11EdgeS005G004082P01U q11EdgeS005G004082Y q11EdgeS005G004082P01LogArgument q11EdgeS005G004082P01AtanArgument q11EdgeS005G004082P01LogValue q11EdgeS005G004082P01AtanValue q11EdgeS005G004082P01
    q11EdgeS005G004082P01LogArgument_exact q11EdgeS005G004082P01AtanArgument_exact q11EdgeS005G004082P01LogValue_exact q11EdgeS005G004082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G004082P01U = N3.frac (259306203657363546767) (266874612228934602500) := by simp only [q11EdgeS005G004082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G004082Y = N3.frac (120429079647500000) (106749844891573841) := by simp only [q11EdgeS005G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (266874612228934602500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 266874612228934602500 ≤ (259306203657363546767 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G004082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 106749844891573841 ≤ (120429079647500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G004082P01LogValue.lo = N3.frac (875278355605) (1099511627776) := by simp only [q11EdgeS005G004082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G004082P01LogValue.hi = N3.frac (875278355607) (1099511627776) := by simp only [q11EdgeS005G004082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (875278355605 : Int) * (2199023255552 : Int) = (875278355605 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P01LogValue.lo) = N3.frac (875278355605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (875278355607 : Int) * (2199023255552 : Int) = (875278355607 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P01LogValue.hi) = N3.frac (875278355607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G004082P01AtanValue.lo = N3.frac (781756197245) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G004082P01AtanValue.hi = N3.frac (781756197247) (1099511627776) := by simp only [q11EdgeS005G004082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((875278355605 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1323744899947 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1323744899947) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (266874612228934602500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (259306203657363546767 : Int) * (-1323744899947 : Int) * (586863478607849360722053038080000 : Int) = (-343255264616053113684887470321349 : Int) * 266874612228934602500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P01LogValue.lo) - (1 : Rat))) = N3.frac (-343255264616053113684887470321349) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (120429079647500000 : Int) * (781756197245 : Int) * (3667896741299058504512831488 : Int) = (2942068104467025783473046875 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G004082Y * q11EdgeS005G004082P01AtanValue.lo) = N3.frac (2942068104467025783473046875) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (586863478607849360722053038080000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-343255264616053113684887470321349 : Int) * 3667896741299058504512831488 + (2942068104467025783473046875 : Int) * 586863478607849360722053038080000) * (586863478607849360722053038080000 : Int) = (127475632098671011670800029678651 : Int) * 586863478607849360722053038080000 * 3667896741299058504512831488 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P01AtanValue.lo)) = N3.frac (127475632098671011670800029678651) (586863478607849360722053038080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((875278355607 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1323744899945 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P01LogValue.hi) - (1 : Rat)) = N3.frac (-1323744899945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (266874612228934602500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (117372695721569872144410607616000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (259306203657363546767 : Int) * (-1323744899945 : Int) * (117372695721569872144410607616000 : Int) = (-68651052923106900255514548645563 : Int) * 266874612228934602500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P01LogValue.hi) - (1 : Rat))) = N3.frac (-68651052923106900255514548645563) (117372695721569872144410607616000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (120429079647500000 : Int) * (781756197247 : Int) * (3667896741299058504512831488 : Int) = (2942068104474552600951015625 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G004082Y * q11EdgeS005G004082P01AtanValue.hi) = N3.frac (2942068104474552600951015625) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (117372695721569872144410607616000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (117372695721569872144410607616000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-68651052923106900255514548645563 : Int) * 3667896741299058504512831488 + (2942068104474552600951015625 : Int) * 117372695721569872144410607616000) * (117372695721569872144410607616000 : Int) = (25495126420078782974917951354437 : Int) * 117372695721569872144410607616000 * 3667896741299058504512831488 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P01AtanValue.hi)) = N3.frac (25495126420078782974917951354437) (117372695721569872144410607616000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (586863478607849360722053038080000 : Nat) := by decide +kernel
  have hInt79 : (238830571094 : Int) * 586863478607849360722053038080000 ≤ (127475632098671011670800029678651 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (127475632098671011670800029678651 : Int) * 1099511627776 < ((238830571094 : Int)+1) * 586863478607849360722053038080000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P01AtanValue.lo))) = N3.frac (238830571094) 1099511627776 := root129_rdn_cert (238830571094 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (117372695721569872144410607616000 : Nat) := by decide +kernel
  have hInt83 : ((238830571099 : Int)-1) * 117372695721569872144410607616000 < (25495126420078782974917951354437 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (25495126420078782974917951354437 : Int) * 1099511627776 ≤ (238830571099 : Int) * 117372695721569872144410607616000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P01AtanValue.hi))) = N3.frac (238830571099) 1099511627776 := root129_rup_cert (238830571099 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G004082P01.g.lo = N3.frac (119415285547) (549755813888) := by simp only [q11EdgeS005G004082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (238830571094 : Int) * 549755813888 = (119415285547 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P01AtanValue.lo))) = q11EdgeS005G004082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G004082P01.g.hi = N3.frac (238830571099) (1099511627776) := by simp only [q11EdgeS005G004082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (238830571099 : Int) * 1099511627776 = (238830571099 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G004082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G004082Y * q11EdgeS005G004082P01AtanValue.hi))) = q11EdgeS005G004082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G004082P01.l.lo = N3.frac (875278355605) (2199023255552) := by simp only [q11EdgeS005G004082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (875278355605 : Int) * 2199023255552 = (875278355605 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P01LogValue.lo) = q11EdgeS005G004082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G004082P01.l.hi = N3.frac (875278355607) (2199023255552) := by simp only [q11EdgeS005G004082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (875278355607 : Int) * 2199023255552 = (875278355607 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G004082P01LogValue.hi) = q11EdgeS005G004082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G004082P01.a.lo = N3.frac (781756197245) (1099511627776) := by simp only [q11EdgeS005G004082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (781756197245 : Int) * 1099511627776 = (781756197245 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G004082P01AtanValue.lo = q11EdgeS005G004082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G004082P01.a.hi = N3.frac (781756197247) (1099511627776) := by simp only [q11EdgeS005G004082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (781756197247 : Int) * 1099511627776 = (781756197247 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G004082P01AtanValue.hi = q11EdgeS005G004082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G004082P01_exact : edge (q11EdgeS005G004082X - pinnedEdge 1) q11EdgeS005G004082Y = q11EdgeS005G004082P01 := by
  rw [q11EdgeS005G004082P01U_exact]
  exact q11EdgeS005G004082P01AtU_exact

end Li2Lean.P0.Q11Data
end
