/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G020.Coordinates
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

def q11EdgeS005G020082P03U : Rat := ((-1372937941108170688881 : Rat) / 5893560295547175811250)
def q11EdgeS005G020082P03LogArgument : Rat := ((32324076772483023606469520615974990097032161 : Rat) / 34734052957250114296434230005917095626562500)
def q11EdgeS005G020082P03AtanArgument : Rat := ((-457645980369390229627 : Rat) / 1839055258137500000000)
theorem q11EdgeS005G020082P03U_exact : q11EdgeS005G020082X - pinnedEdge 3 = q11EdgeS005G020082P03U := by
  have hBridge1 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5893560295547175811250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((9242148974435256772601 : Int) * 32 - (20 : Int) * 23574241182188703245000) * (5893560295547175811250 : Int) = (-1372937941108170688881 : Int) * 23574241182188703245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082X - pinnedEdge 3) = N3.frac (-1372937941108170688881) (5893560295547175811250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G020082P03U = N3.frac (-1372937941108170688881) (5893560295547175811250) := by simp only [q11EdgeS005G020082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (5893560295547175811250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5893560295547175811250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1372937941108170688881 : Int) * 5893560295547175811250 = (-1372937941108170688881 : Int) * 5893560295547175811250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G020082X - pinnedEdge 3) = q11EdgeS005G020082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G020082P03LogArgument_exact : q11EdgeS005G020082P03U ^ 2 + q11EdgeS005G020082Y ^ 2 = q11EdgeS005G020082P03LogArgument := by
  have hBridge1 : q11EdgeS005G020082P03U = N3.frac (-1372937941108170688881) (5893560295547175811250) := by simp only [q11EdgeS005G020082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5893560295547175811250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (5893560295547175811250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (34734052957250114296434230005917095626562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1372937941108170688881 : Int) * (-1372937941108170688881 : Int) * (34734052957250114296434230005917095626562500 : Int) = (1884958590134342766749364365974990097032161 : Int) * 5893560295547175811250 * 5893560295547175811250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P03U * q11EdgeS005G020082P03U) = N3.frac (1884958590134342766749364365974990097032161) (34734052957250114296434230005917095626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P03U ^ 2) = (q11EdgeS005G020082P03U * q11EdgeS005G020082P03U) := pow_two q11EdgeS005G020082P03U
  have hBridge8 : (q11EdgeS005G020082P03U ^ 2) = N3.frac (1884958590134342766749364365974990097032161) (34734052957250114296434230005917095626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22229793892640073149717907203786941201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4413732619530000000 : Int) * (4413732619530000000 : Int) * (22229793892640073149717907203786941201 : Int) = (19481035636703155737420900000000000000 : Int) * 4714848236437740649 * 4714848236437740649 := by decide +kernel
  have hBridge14 : (q11EdgeS005G020082Y * q11EdgeS005G020082Y) = N3.frac (19481035636703155737420900000000000000) (22229793892640073149717907203786941201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G020082Y ^ 2) = (q11EdgeS005G020082Y * q11EdgeS005G020082Y) := pow_two q11EdgeS005G020082Y
  have hBridge16 : (q11EdgeS005G020082Y ^ 2) = N3.frac (19481035636703155737420900000000000000) (22229793892640073149717907203786941201) := hBridge15.trans hBridge14
  have hInt17 : (34734052957250114296434230005917095626562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22229793892640073149717907203786941201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (34734052957250114296434230005917095626562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1884958590134342766749364365974990097032161 : Int) * 22229793892640073149717907203786941201 + (19481035636703155737420900000000000000 : Int) * 34734052957250114296434230005917095626562500) * (34734052957250114296434230005917095626562500 : Int) = (32324076772483023606469520615974990097032161 : Int) * 34734052957250114296434230005917095626562500 * 22229793892640073149717907203786941201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G020082P03U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = N3.frac (32324076772483023606469520615974990097032161) (34734052957250114296434230005917095626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G020082P03LogArgument = N3.frac (32324076772483023606469520615974990097032161) (34734052957250114296434230005917095626562500) := by simp only [q11EdgeS005G020082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (34734052957250114296434230005917095626562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (34734052957250114296434230005917095626562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32324076772483023606469520615974990097032161 : Int) * 34734052957250114296434230005917095626562500 = (32324076772483023606469520615974990097032161 : Int) * 34734052957250114296434230005917095626562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G020082P03U ^ 2) + (q11EdgeS005G020082Y ^ 2)) = q11EdgeS005G020082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G020082P03AtanArgument_exact : q11EdgeS005G020082P03U / q11EdgeS005G020082Y = q11EdgeS005G020082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G020082P03U = N3.frac (-1372937941108170688881) (5893560295547175811250) := by simp only [q11EdgeS005G020082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5893560295547175811250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1839055258137500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4413732619530000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1372937941108170688881 : Int) * 4714848236437740649 * (1839055258137500000000 : Int) = (-457645980369390229627 : Int) * 5893560295547175811250 * (4413732619530000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P03U / q11EdgeS005G020082Y) = N3.frac (-457645980369390229627) (1839055258137500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G020082P03AtanArgument = N3.frac (-457645980369390229627) (1839055258137500000000) := by simp only [q11EdgeS005G020082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1839055258137500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1839055258137500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-457645980369390229627 : Int) * 1839055258137500000000 = (-457645980369390229627 : Int) * 1839055258137500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P03U / q11EdgeS005G020082Y) = q11EdgeS005G020082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G020082P03LogK : Int := 0
def q11EdgeS005G020082P03LogDown : Rat := ((1023223472141 : Rat) / 1099511627776)
def q11EdgeS005G020082P03LogUp : Rat := ((511611736071 : Rat) / 549755813888)
def q11EdgeS005G020082P03LogY : Rat := ((-76288155635 : Rat) / 2122735099917)
theorem q11EdgeS005G020082P03LogK_exact : logRed q11EdgeS005G020082P03LogArgument = q11EdgeS005G020082P03LogK := by
  have hBridge1 : q11EdgeS005G020082P03LogArgument = N3.frac (32324076772483023606469520615974990097032161) (34734052957250114296434230005917095626562500) := by simp only [q11EdgeS005G020082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34734052957250114296434230005917095626562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (6503220950647790430434267868493058865422441 : Int) * 32324076772483023606469520615974990097032161 + (-6052003592436554182058925532124366918653682 : Int) * 34734052957250114296434230005917095626562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G020082P03LogArgument.num = (32324076772483023606469520615974990097032161 : Int) ∧ q11EdgeS005G020082P03LogArgument.den = (34734052957250114296434230005917095626562500 : Nat) := N3.canonical hInt2 (6503220950647790430434267868493058865422441) (-6052003592436554182058925532124366918653682) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 32324076772483023606469520615974990097032161 := by decide +kernel
  have hInt6 : (32324076772483023606469520615974990097032161 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 32324076772483023606469520615974990097032161 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 34734052957250114296434230005917095626562500 := by decide +kernel
  have hInt9 : (34734052957250114296434230005917095626562500 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 34734052957250114296434230005917095626562500 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (34734052957250114296434230005917095626562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (34734052957250114296434230005917095626562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (32324076772483023606469520615974990097032161 : Int) * 1 * (34734052957250114296434230005917095626562500 : Int) = (32324076772483023606469520615974990097032161 : Int) * 34734052957250114296434230005917095626562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P03LogArgument / pow2z (0 : Int)) = N3.frac (32324076772483023606469520615974990097032161) (34734052957250114296434230005917095626562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (34734052957250114296434230005917095626562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (32324076772483023606469520615974990097032161 : Int) * 3 ≤ (4 : Int) * 34734052957250114296434230005917095626562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G020082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (34734052957250114296434230005917095626562500 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 34734052957250114296434230005917095626562500 ≤ (32324076772483023606469520615974990097032161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G020082P03LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G020082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G020082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 32324076772483023606469520615974990097032161 : Int) - (Nat.log2 34734052957250114296434230005917095626562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G020082P03LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G020082P03LogDown_exact : rdn (q11EdgeS005G020082P03LogArgument / pow2z q11EdgeS005G020082P03LogK) = q11EdgeS005G020082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G020082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P03LogArgument = N3.frac (32324076772483023606469520615974990097032161) (34734052957250114296434230005917095626562500) := by simp only [q11EdgeS005G020082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (34734052957250114296434230005917095626562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34734052957250114296434230005917095626562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32324076772483023606469520615974990097032161 : Int) * 1 * (34734052957250114296434230005917095626562500 : Int) = (32324076772483023606469520615974990097032161 : Int) * 34734052957250114296434230005917095626562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P03LogArgument / pow2z q11EdgeS005G020082P03LogK) = N3.frac (32324076772483023606469520615974990097032161) (34734052957250114296434230005917095626562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (34734052957250114296434230005917095626562500 : Nat) := by decide +kernel
  have hInt17 : (1023223472141 : Int) * 34734052957250114296434230005917095626562500 ≤ (32324076772483023606469520615974990097032161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (32324076772483023606469520615974990097032161 : Int) * 1099511627776 < ((1023223472141 : Int)+1) * 34734052957250114296434230005917095626562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G020082P03LogArgument / pow2z q11EdgeS005G020082P03LogK)) = N3.frac (1023223472141) 1099511627776 := root129_rdn_cert (1023223472141 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P03LogDown = N3.frac (1023223472141) (1099511627776) := by simp only [q11EdgeS005G020082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1023223472141 : Int) * 1099511627776 = (1023223472141 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G020082P03LogArgument / pow2z q11EdgeS005G020082P03LogK)) = q11EdgeS005G020082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P03LogUp_exact : rup (q11EdgeS005G020082P03LogArgument / pow2z q11EdgeS005G020082P03LogK) = q11EdgeS005G020082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G020082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G020082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G020082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P03LogArgument = N3.frac (32324076772483023606469520615974990097032161) (34734052957250114296434230005917095626562500) := by simp only [q11EdgeS005G020082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (34734052957250114296434230005917095626562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (34734052957250114296434230005917095626562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32324076772483023606469520615974990097032161 : Int) * 1 * (34734052957250114296434230005917095626562500 : Int) = (32324076772483023606469520615974990097032161 : Int) * 34734052957250114296434230005917095626562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P03LogArgument / pow2z q11EdgeS005G020082P03LogK) = N3.frac (32324076772483023606469520615974990097032161) (34734052957250114296434230005917095626562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (34734052957250114296434230005917095626562500 : Nat) := by decide +kernel
  have hInt17 : ((1023223472142 : Int)-1) * 34734052957250114296434230005917095626562500 < (32324076772483023606469520615974990097032161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (32324076772483023606469520615974990097032161 : Int) * 1099511627776 ≤ (1023223472142 : Int) * 34734052957250114296434230005917095626562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G020082P03LogArgument / pow2z q11EdgeS005G020082P03LogK)) = N3.frac (1023223472142) 1099511627776 := root129_rup_cert (1023223472142 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G020082P03LogUp = N3.frac (511611736071) (549755813888) := by simp only [q11EdgeS005G020082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1023223472142 : Int) * 549755813888 = (511611736071 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G020082P03LogArgument / pow2z q11EdgeS005G020082P03LogK)) = q11EdgeS005G020082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G020082P03LogY_exact : logCoordinate q11EdgeS005G020082P03LogDown = q11EdgeS005G020082P03LogY := by
  have hBridge1 : q11EdgeS005G020082P03LogDown = N3.frac (1023223472141) (1099511627776) := by simp only [q11EdgeS005G020082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1023223472141 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-76288155635 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G020082P03LogDown - (1 : Rat)) = N3.frac (-76288155635) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1023223472141 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2122735099917 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G020082P03LogDown + (1 : Rat)) = N3.frac (2122735099917) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-76288155635 : Int) * 1099511627776 * (2122735099917 : Int) = (-76288155635 : Int) * 1099511627776 * (2122735099917 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G020082P03LogDown - (1 : Rat)) / (q11EdgeS005G020082P03LogDown + (1 : Rat))) = N3.frac (-76288155635) (2122735099917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G020082P03LogDown = ((q11EdgeS005G020082P03LogDown - (1 : Rat)) / (q11EdgeS005G020082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G020082P03LogDown = N3.frac (-76288155635) (2122735099917) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G020082P03LogY = N3.frac (-76288155635) (2122735099917) := by simp only [q11EdgeS005G020082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-76288155635 : Int) * 2122735099917 = (-76288155635 : Int) * 2122735099917 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G020082P03LogDown = q11EdgeS005G020082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G020082P03LogH0 : Rat := ((5299953422750679263423104198704134090612591653880118774970211755154059407647864498684786133252590246166394672036884150691124 : Rat) / 5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799)
def q11EdgeS005G020082P03LogH1 : Rat := ((392201140459417929617146233209741266978362786615983877495762484739613224659165864051900171381201277 : Rat) / 1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191)
def q11EdgeS005G020082P03LogH2 : Rat := ((261157587647805643642745336773469287490074323419516885867413045186071245344 : Rat) / 1304583171736919229433678362082413815277251499461269481987367322935405953595)
def q11EdgeS005G020082P03LogH3 : Rat := ((8280349046483346184524637734017829425109793748453 : Rat) / 57904213294130301162866616928154806014967390914471)
def q11EdgeS005G020082P03LogH4 : Rat := ((612573164108984019108084 : Rat) / 5507338594290666189719531)
def q11EdgeS005G020082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P03LogP1 : Rat := ((5819882690189982253225 : Rat) / 4506004304419635973406889)
def q11EdgeS005G020082P03LogP2 : Rat := ((33871034527572984953938841607040448022900625 : Rat) / 20304074791448287420745437104677659252001552658321)
def q11EdgeS005G020082P03LogP3 : Rat := ((197125447545849238303669200659654809545675995366785407137760765625 : Rat) / 91490248407524205700543677340844605227235819442738379256256929140924573369)
def q11EdgeS005G020082P03LogP4 : Rat := ((1147246979968041300045956329194342658976482366851870356101232877195165319484438625390625 : Rat) / 412255453136725816318560641502321975352317395317816928243288634539707919335320843282531861770539041)
def q11EdgeS005G020082P03LogP5 : Rat := ((6676842840088736881602462369446685566376093911206519971936700489704733742765791305750323571157182633291015625 : Rat) / 1857624846354554047168675734730871550363697984422642540766464569932921762418735748137308148083657113466000223908474752853449)
def q11EdgeS005G020082P03LogP6 : Rat := ((38858442070151359488392016797030146055280828704053438218838906698326601246687607775888138189393231847980269745772497295586181640625 : Rat) / 8370465553670485457167487781350742766373670360368350745574453965990726579097842902246268110327507517483768079869838504052095506209982981234664010161)
theorem q11EdgeS005G020082P03LogH6_exact : hsum (q11EdgeS005G020082P03LogY ^ 2) 6 0 = q11EdgeS005G020082P03LogH6 := by
  have hBridge1 : q11EdgeS005G020082P03LogY = N3.frac (-76288155635) (2122735099917) := by simp only [q11EdgeS005G020082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-76288155635 : Int) * (-76288155635 : Int) * (4506004304419635973406889 : Int) = (5819882690189982253225 : Int) * 2122735099917 * 2122735099917 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) = N3.frac (5819882690189982253225) (4506004304419635973406889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P03LogY ^ 2) = (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) := pow_two q11EdgeS005G020082P03LogY
  have hBridge8 : (q11EdgeS005G020082P03LogY ^ 2) = N3.frac (5819882690189982253225) (4506004304419635973406889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G020082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G020082P03LogH5_exact : hsum (q11EdgeS005G020082P03LogY ^ 2) 5 1 = q11EdgeS005G020082P03LogH5 := by
  have hBridge1 : q11EdgeS005G020082P03LogY = N3.frac (-76288155635) (2122735099917) := by simp only [q11EdgeS005G020082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-76288155635 : Int) * (-76288155635 : Int) * (4506004304419635973406889 : Int) = (5819882690189982253225 : Int) * 2122735099917 * 2122735099917 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) = N3.frac (5819882690189982253225) (4506004304419635973406889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P03LogY ^ 2) = (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) := pow_two q11EdgeS005G020082P03LogY
  have hBridge8 : (q11EdgeS005G020082P03LogY ^ 2) = N3.frac (5819882690189982253225) (4506004304419635973406889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5819882690189982253225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4506004304419635973406889 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH6)) = q11EdgeS005G020082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P03LogY ^ 2) 5 0 q11EdgeS005G020082P03LogH6 q11EdgeS005G020082P03LogH5 q11EdgeS005G020082P03LogH6_exact hBridge32
theorem q11EdgeS005G020082P03LogH4_exact : hsum (q11EdgeS005G020082P03LogY ^ 2) 4 2 = q11EdgeS005G020082P03LogH4 := by
  have hBridge1 : q11EdgeS005G020082P03LogY = N3.frac (-76288155635) (2122735099917) := by simp only [q11EdgeS005G020082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-76288155635 : Int) * (-76288155635 : Int) * (4506004304419635973406889 : Int) = (5819882690189982253225 : Int) * 2122735099917 * 2122735099917 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) = N3.frac (5819882690189982253225) (4506004304419635973406889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P03LogY ^ 2) = (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) := pow_two q11EdgeS005G020082P03LogY
  have hBridge8 : (q11EdgeS005G020082P03LogY ^ 2) = N3.frac (5819882690189982253225) (4506004304419635973406889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P03LogH4 = N3.frac (612573164108984019108084) (5507338594290666189719531) := by simp only [q11EdgeS005G020082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49566047348615995707475779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5819882690189982253225 : Int) * (1 : Int) * (49566047348615995707475779 : Int) = (5819882690189982253225 : Int) * 4506004304419635973406889 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH5) = N3.frac (5819882690189982253225) (49566047348615995707475779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49566047348615995707475779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5507338594290666189719531 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 49566047348615995707475779 + (5819882690189982253225 : Int) * 9) * (5507338594290666189719531 : Int) = (612573164108984019108084 : Int) * 9 * 49566047348615995707475779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH5)) = N3.frac (612573164108984019108084) (5507338594290666189719531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5507338594290666189719531 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5507338594290666189719531 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (612573164108984019108084 : Int) * 5507338594290666189719531 = (612573164108984019108084 : Int) * 5507338594290666189719531 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH5)) = q11EdgeS005G020082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P03LogY ^ 2) 4 1 q11EdgeS005G020082P03LogH5 q11EdgeS005G020082P03LogH4 q11EdgeS005G020082P03LogH5_exact hBridge32
theorem q11EdgeS005G020082P03LogH3_exact : hsum (q11EdgeS005G020082P03LogY ^ 2) 3 3 = q11EdgeS005G020082P03LogH3 := by
  have hBridge1 : q11EdgeS005G020082P03LogY = N3.frac (-76288155635) (2122735099917) := by simp only [q11EdgeS005G020082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-76288155635 : Int) * (-76288155635 : Int) * (4506004304419635973406889 : Int) = (5819882690189982253225 : Int) * 2122735099917 * 2122735099917 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) = N3.frac (5819882690189982253225) (4506004304419635973406889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P03LogY ^ 2) = (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) := pow_two q11EdgeS005G020082P03LogY
  have hBridge8 : (q11EdgeS005G020082P03LogY ^ 2) = N3.frac (5819882690189982253225) (4506004304419635973406889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P03LogH3 = N3.frac (8280349046483346184524637734017829425109793748453) (57904213294130301162866616928154806014967390914471) := by simp only [q11EdgeS005G020082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P03LogH4 = N3.frac (612573164108984019108084) (5507338594290666189719531) := by simp only [q11EdgeS005G020082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5507338594290666189719531 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8272030470590043023266659561164972287852484416353 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5819882690189982253225 : Int) * (612573164108984019108084 : Int) * (8272030470590043023266659561164972287852484416353 : Int) = (1188367984757594465425453264693876751044190300 : Int) * 4506004304419635973406889 * 5507338594290666189719531 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH4) = N3.frac (1188367984757594465425453264693876751044190300) (8272030470590043023266659561164972287852484416353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8272030470590043023266659561164972287852484416353 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (57904213294130301162866616928154806014967390914471 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8272030470590043023266659561164972287852484416353 + (1188367984757594465425453264693876751044190300 : Int) * 7) * (57904213294130301162866616928154806014967390914471 : Int) = (8280349046483346184524637734017829425109793748453 : Int) * 7 * 8272030470590043023266659561164972287852484416353 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH4)) = N3.frac (8280349046483346184524637734017829425109793748453) (57904213294130301162866616928154806014967390914471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57904213294130301162866616928154806014967390914471 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (57904213294130301162866616928154806014967390914471 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8280349046483346184524637734017829425109793748453 : Int) * 57904213294130301162866616928154806014967390914471 = (8280349046483346184524637734017829425109793748453 : Int) * 57904213294130301162866616928154806014967390914471 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH4)) = q11EdgeS005G020082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P03LogY ^ 2) 3 2 q11EdgeS005G020082P03LogH4 q11EdgeS005G020082P03LogH3 q11EdgeS005G020082P03LogH4_exact hBridge32
theorem q11EdgeS005G020082P03LogH2_exact : hsum (q11EdgeS005G020082P03LogY ^ 2) 2 4 = q11EdgeS005G020082P03LogH2 := by
  have hBridge1 : q11EdgeS005G020082P03LogY = N3.frac (-76288155635) (2122735099917) := by simp only [q11EdgeS005G020082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-76288155635 : Int) * (-76288155635 : Int) * (4506004304419635973406889 : Int) = (5819882690189982253225 : Int) * 2122735099917 * 2122735099917 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) = N3.frac (5819882690189982253225) (4506004304419635973406889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P03LogY ^ 2) = (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) := pow_two q11EdgeS005G020082P03LogY
  have hBridge8 : (q11EdgeS005G020082P03LogY ^ 2) = N3.frac (5819882690189982253225) (4506004304419635973406889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P03LogH2 = N3.frac (261157587647805643642745336773469287490074323419516885867413045186071245344) (1304583171736919229433678362082413815277251499461269481987367322935405953595) := by simp only [q11EdgeS005G020082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P03LogH3 = N3.frac (8280349046483346184524637734017829425109793748453) (57904213294130301162866616928154806014967390914471) := by simp only [q11EdgeS005G020082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (57904213294130301162866616928154806014967390914471 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (260916634347383845886735672416482763055450299892253896397473464587081190719 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5819882690189982253225 : Int) * (8280349046483346184524637734017829425109793748453 : Int) * (260916634347383845886735672416482763055450299892253896397473464587081190719 : Int) = (48190660084359551201932871397304886924804705452597893987916119798010925 : Int) * 4506004304419635973406889 * 57904213294130301162866616928154806014967390914471 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH3) = N3.frac (48190660084359551201932871397304886924804705452597893987916119798010925) (260916634347383845886735672416482763055450299892253896397473464587081190719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (260916634347383845886735672416482763055450299892253896397473464587081190719 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1304583171736919229433678362082413815277251499461269481987367322935405953595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 260916634347383845886735672416482763055450299892253896397473464587081190719 + (48190660084359551201932871397304886924804705452597893987916119798010925 : Int) * 5) * (1304583171736919229433678362082413815277251499461269481987367322935405953595 : Int) = (261157587647805643642745336773469287490074323419516885867413045186071245344 : Int) * 5 * 260916634347383845886735672416482763055450299892253896397473464587081190719 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH3)) = N3.frac (261157587647805643642745336773469287490074323419516885867413045186071245344) (1304583171736919229433678362082413815277251499461269481987367322935405953595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1304583171736919229433678362082413815277251499461269481987367322935405953595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1304583171736919229433678362082413815277251499461269481987367322935405953595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (261157587647805643642745336773469287490074323419516885867413045186071245344 : Int) * 1304583171736919229433678362082413815277251499461269481987367322935405953595 = (261157587647805643642745336773469287490074323419516885867413045186071245344 : Int) * 1304583171736919229433678362082413815277251499461269481987367322935405953595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH3)) = q11EdgeS005G020082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P03LogY ^ 2) 2 3 q11EdgeS005G020082P03LogH3 q11EdgeS005G020082P03LogH2 q11EdgeS005G020082P03LogH3_exact hBridge32
theorem q11EdgeS005G020082P03LogH1_exact : hsum (q11EdgeS005G020082P03LogY ^ 2) 1 5 = q11EdgeS005G020082P03LogH1 := by
  have hBridge1 : q11EdgeS005G020082P03LogY = N3.frac (-76288155635) (2122735099917) := by simp only [q11EdgeS005G020082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-76288155635 : Int) * (-76288155635 : Int) * (4506004304419635973406889 : Int) = (5819882690189982253225 : Int) * 2122735099917 * 2122735099917 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) = N3.frac (5819882690189982253225) (4506004304419635973406889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P03LogY ^ 2) = (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) := pow_two q11EdgeS005G020082P03LogY
  have hBridge8 : (q11EdgeS005G020082P03LogY ^ 2) = N3.frac (5819882690189982253225) (4506004304419635973406889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P03LogH1 = N3.frac (392201140459417929617146233209741266978362786615983877495762484739613224659165864051900171381201277) (1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191) := by simp only [q11EdgeS005G020082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P03LogH2 = N3.frac (261157587647805643642745336773469287490074323419516885867413045186071245344) (1304583171736919229433678362082413815277251499461269481987367322935405953595) := by simp only [q11EdgeS005G020082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1304583171736919229433678362082413815277251499461269481987367322935405953595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5819882690189982253225 : Int) * (261157587647805643642745336773469287490074323419516885867413045186071245344 : Int) * (1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191 : Int) = (303981304752647437773771534694450902703040449664081511401684004335326031762099449987166982046880 : Int) * 4506004304419635973406889 * 1304583171736919229433678362082413815277251499461269481987367322935405953595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH2) = N3.frac (303981304752647437773771534694450902703040449664081511401684004335326031762099449987166982046880) (1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191 + (303981304752647437773771534694450902703040449664081511401684004335326031762099449987166982046880 : Int) * 3) * (1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191 : Int) = (392201140459417929617146233209741266978362786615983877495762484739613224659165864051900171381201277 : Int) * 3 * 1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH2)) = N3.frac (392201140459417929617146233209741266978362786615983877495762484739613224659165864051900171381201277) (1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (392201140459417929617146233209741266978362786615983877495762484739613224659165864051900171381201277 : Int) * 1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191 = (392201140459417929617146233209741266978362786615983877495762484739613224659165864051900171381201277 : Int) * 1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH2)) = q11EdgeS005G020082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P03LogY ^ 2) 1 4 q11EdgeS005G020082P03LogH2 q11EdgeS005G020082P03LogH1 q11EdgeS005G020082P03LogH2_exact hBridge32
theorem q11EdgeS005G020082P03LogH0_exact : hsum (q11EdgeS005G020082P03LogY ^ 2) 0 6 = q11EdgeS005G020082P03LogH0 := by
  have hBridge1 : q11EdgeS005G020082P03LogY = N3.frac (-76288155635) (2122735099917) := by simp only [q11EdgeS005G020082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-76288155635 : Int) * (-76288155635 : Int) * (4506004304419635973406889 : Int) = (5819882690189982253225 : Int) * 2122735099917 * 2122735099917 := by decide +kernel
  have hBridge6 : (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) = N3.frac (5819882690189982253225) (4506004304419635973406889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P03LogY ^ 2) = (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) := pow_two q11EdgeS005G020082P03LogY
  have hBridge8 : (q11EdgeS005G020082P03LogY ^ 2) = N3.frac (5819882690189982253225) (4506004304419635973406889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G020082P03LogH0 = N3.frac (5299953422750679263423104198704134090612591653880118774970211755154059407647864498684786133252590246166394672036884150691124) (5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799) := by simp only [q11EdgeS005G020082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G020082P03LogH1 = N3.frac (392201140459417929617146233209741266978362786615983877495762484739613224659165864051900171381201277) (1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191) := by simp only [q11EdgeS005G020082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5819882690189982253225 : Int) * (392201140459417929617146233209741266978362786615983877495762484739613224659165864051900171381201277 : Int) * (5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799 : Int) = (2282564628432536312436362619796706242045550156286343895479463123134381490729216959870303532531070726319959409011707368325 : Int) * 4506004304419635973406889 * 1175691477463995846538117385025140448226979238498959387953082402205833695882211293805739013197463191 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH1) = N3.frac (2282564628432536312436362619796706242045550156286343895479463123134381490729216959870303532531070726319959409011707368325) (5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799 + (2282564628432536312436362619796706242045550156286343895479463123134381490729216959870303532531070726319959409011707368325 : Int) * 1) * (5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799 : Int) = (5299953422750679263423104198704134090612591653880118774970211755154059407647864498684786133252590246166394672036884150691124 : Int) * 1 * 5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH1)) = N3.frac (5299953422750679263423104198704134090612591653880118774970211755154059407647864498684786133252590246166394672036884150691124) (5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5299953422750679263423104198704134090612591653880118774970211755154059407647864498684786133252590246166394672036884150691124 : Int) * 5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799 = (5299953422750679263423104198704134090612591653880118774970211755154059407647864498684786133252590246166394672036884150691124 : Int) * 5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G020082P03LogY ^ 2) * q11EdgeS005G020082P03LogH1)) = q11EdgeS005G020082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G020082P03LogY ^ 2) 0 5 q11EdgeS005G020082P03LogH1 q11EdgeS005G020082P03LogH0 q11EdgeS005G020082P03LogH1_exact hBridge32
theorem q11EdgeS005G020082P03LogP0_exact : (q11EdgeS005G020082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P03LogP0 := by
  have hBridge1 : q11EdgeS005G020082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G020082P03LogP1_exact : (q11EdgeS005G020082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P03LogP1 := by
  have hBridge1 : q11EdgeS005G020082P03LogP1 = N3.frac (5819882690189982253225) (4506004304419635973406889) := by simp only [q11EdgeS005G020082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P03LogY = N3.frac (-76288155635) (2122735099917) := by simp only [q11EdgeS005G020082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-76288155635 : Int) * (-76288155635 : Int) * (4506004304419635973406889 : Int) = (5819882690189982253225 : Int) * 2122735099917 * 2122735099917 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) = N3.frac (5819882690189982253225) (4506004304419635973406889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P03LogY ^ 2) = (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) := pow_two q11EdgeS005G020082P03LogY
  have hBridge10 : (q11EdgeS005G020082P03LogY ^ 2) = N3.frac (5819882690189982253225) (4506004304419635973406889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5819882690189982253225 : Int) * (4506004304419635973406889 : Int) = (5819882690189982253225 : Int) * 1 * 4506004304419635973406889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P03LogP0 * (q11EdgeS005G020082P03LogY ^ 2)) = N3.frac (5819882690189982253225) (4506004304419635973406889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5819882690189982253225 : Int) * 4506004304419635973406889 = (5819882690189982253225 : Int) * 4506004304419635973406889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P03LogP0 * (q11EdgeS005G020082P03LogY ^ 2)) = q11EdgeS005G020082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P03LogY ^ 2) 0 q11EdgeS005G020082P03LogP0 q11EdgeS005G020082P03LogP1 q11EdgeS005G020082P03LogP0_exact hBridge19
theorem q11EdgeS005G020082P03LogP2_exact : (q11EdgeS005G020082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P03LogP2 := by
  have hBridge1 : q11EdgeS005G020082P03LogP2 = N3.frac (33871034527572984953938841607040448022900625) (20304074791448287420745437104677659252001552658321) := by simp only [q11EdgeS005G020082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P03LogP1 = N3.frac (5819882690189982253225) (4506004304419635973406889) := by simp only [q11EdgeS005G020082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P03LogY = N3.frac (-76288155635) (2122735099917) := by simp only [q11EdgeS005G020082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-76288155635 : Int) * (-76288155635 : Int) * (4506004304419635973406889 : Int) = (5819882690189982253225 : Int) * 2122735099917 * 2122735099917 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) = N3.frac (5819882690189982253225) (4506004304419635973406889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P03LogY ^ 2) = (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) := pow_two q11EdgeS005G020082P03LogY
  have hBridge10 : (q11EdgeS005G020082P03LogY ^ 2) = N3.frac (5819882690189982253225) (4506004304419635973406889) := hBridge9.trans hBridge8
  have hInt11 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20304074791448287420745437104677659252001552658321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5819882690189982253225 : Int) * (5819882690189982253225 : Int) * (20304074791448287420745437104677659252001552658321 : Int) = (33871034527572984953938841607040448022900625 : Int) * 4506004304419635973406889 * 4506004304419635973406889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P03LogP1 * (q11EdgeS005G020082P03LogY ^ 2)) = N3.frac (33871034527572984953938841607040448022900625) (20304074791448287420745437104677659252001552658321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20304074791448287420745437104677659252001552658321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20304074791448287420745437104677659252001552658321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33871034527572984953938841607040448022900625 : Int) * 20304074791448287420745437104677659252001552658321 = (33871034527572984953938841607040448022900625 : Int) * 20304074791448287420745437104677659252001552658321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P03LogP1 * (q11EdgeS005G020082P03LogY ^ 2)) = q11EdgeS005G020082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P03LogY ^ 2) 1 q11EdgeS005G020082P03LogP1 q11EdgeS005G020082P03LogP2 q11EdgeS005G020082P03LogP1_exact hBridge19
theorem q11EdgeS005G020082P03LogP3_exact : (q11EdgeS005G020082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P03LogP3 := by
  have hBridge1 : q11EdgeS005G020082P03LogP3 = N3.frac (197125447545849238303669200659654809545675995366785407137760765625) (91490248407524205700543677340844605227235819442738379256256929140924573369) := by simp only [q11EdgeS005G020082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P03LogP2 = N3.frac (33871034527572984953938841607040448022900625) (20304074791448287420745437104677659252001552658321) := by simp only [q11EdgeS005G020082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P03LogY = N3.frac (-76288155635) (2122735099917) := by simp only [q11EdgeS005G020082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-76288155635 : Int) * (-76288155635 : Int) * (4506004304419635973406889 : Int) = (5819882690189982253225 : Int) * 2122735099917 * 2122735099917 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) = N3.frac (5819882690189982253225) (4506004304419635973406889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P03LogY ^ 2) = (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) := pow_two q11EdgeS005G020082P03LogY
  have hBridge10 : (q11EdgeS005G020082P03LogY ^ 2) = N3.frac (5819882690189982253225) (4506004304419635973406889) := hBridge9.trans hBridge8
  have hInt11 : (20304074791448287420745437104677659252001552658321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (91490248407524205700543677340844605227235819442738379256256929140924573369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33871034527572984953938841607040448022900625 : Int) * (5819882690189982253225 : Int) * (91490248407524205700543677340844605227235819442738379256256929140924573369 : Int) = (197125447545849238303669200659654809545675995366785407137760765625 : Int) * 20304074791448287420745437104677659252001552658321 * 4506004304419635973406889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P03LogP2 * (q11EdgeS005G020082P03LogY ^ 2)) = N3.frac (197125447545849238303669200659654809545675995366785407137760765625) (91490248407524205700543677340844605227235819442738379256256929140924573369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (91490248407524205700543677340844605227235819442738379256256929140924573369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (91490248407524205700543677340844605227235819442738379256256929140924573369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (197125447545849238303669200659654809545675995366785407137760765625 : Int) * 91490248407524205700543677340844605227235819442738379256256929140924573369 = (197125447545849238303669200659654809545675995366785407137760765625 : Int) * 91490248407524205700543677340844605227235819442738379256256929140924573369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P03LogP2 * (q11EdgeS005G020082P03LogY ^ 2)) = q11EdgeS005G020082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P03LogY ^ 2) 2 q11EdgeS005G020082P03LogP2 q11EdgeS005G020082P03LogP3 q11EdgeS005G020082P03LogP2_exact hBridge19
theorem q11EdgeS005G020082P03LogP4_exact : (q11EdgeS005G020082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P03LogP4 := by
  have hBridge1 : q11EdgeS005G020082P03LogP4 = N3.frac (1147246979968041300045956329194342658976482366851870356101232877195165319484438625390625) (412255453136725816318560641502321975352317395317816928243288634539707919335320843282531861770539041) := by simp only [q11EdgeS005G020082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P03LogP3 = N3.frac (197125447545849238303669200659654809545675995366785407137760765625) (91490248407524205700543677340844605227235819442738379256256929140924573369) := by simp only [q11EdgeS005G020082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P03LogY = N3.frac (-76288155635) (2122735099917) := by simp only [q11EdgeS005G020082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-76288155635 : Int) * (-76288155635 : Int) * (4506004304419635973406889 : Int) = (5819882690189982253225 : Int) * 2122735099917 * 2122735099917 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) = N3.frac (5819882690189982253225) (4506004304419635973406889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P03LogY ^ 2) = (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) := pow_two q11EdgeS005G020082P03LogY
  have hBridge10 : (q11EdgeS005G020082P03LogY ^ 2) = N3.frac (5819882690189982253225) (4506004304419635973406889) := hBridge9.trans hBridge8
  have hInt11 : (91490248407524205700543677340844605227235819442738379256256929140924573369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (412255453136725816318560641502321975352317395317816928243288634539707919335320843282531861770539041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (197125447545849238303669200659654809545675995366785407137760765625 : Int) * (5819882690189982253225 : Int) * (412255453136725816318560641502321975352317395317816928243288634539707919335320843282531861770539041 : Int) = (1147246979968041300045956329194342658976482366851870356101232877195165319484438625390625 : Int) * 91490248407524205700543677340844605227235819442738379256256929140924573369 * 4506004304419635973406889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P03LogP3 * (q11EdgeS005G020082P03LogY ^ 2)) = N3.frac (1147246979968041300045956329194342658976482366851870356101232877195165319484438625390625) (412255453136725816318560641502321975352317395317816928243288634539707919335320843282531861770539041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (412255453136725816318560641502321975352317395317816928243288634539707919335320843282531861770539041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (412255453136725816318560641502321975352317395317816928243288634539707919335320843282531861770539041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1147246979968041300045956329194342658976482366851870356101232877195165319484438625390625 : Int) * 412255453136725816318560641502321975352317395317816928243288634539707919335320843282531861770539041 = (1147246979968041300045956329194342658976482366851870356101232877195165319484438625390625 : Int) * 412255453136725816318560641502321975352317395317816928243288634539707919335320843282531861770539041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P03LogP3 * (q11EdgeS005G020082P03LogY ^ 2)) = q11EdgeS005G020082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P03LogY ^ 2) 3 q11EdgeS005G020082P03LogP3 q11EdgeS005G020082P03LogP4 q11EdgeS005G020082P03LogP3_exact hBridge19
theorem q11EdgeS005G020082P03LogP5_exact : (q11EdgeS005G020082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P03LogP5 := by
  have hBridge1 : q11EdgeS005G020082P03LogP5 = N3.frac (6676842840088736881602462369446685566376093911206519971936700489704733742765791305750323571157182633291015625) (1857624846354554047168675734730871550363697984422642540766464569932921762418735748137308148083657113466000223908474752853449) := by simp only [q11EdgeS005G020082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P03LogP4 = N3.frac (1147246979968041300045956329194342658976482366851870356101232877195165319484438625390625) (412255453136725816318560641502321975352317395317816928243288634539707919335320843282531861770539041) := by simp only [q11EdgeS005G020082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P03LogY = N3.frac (-76288155635) (2122735099917) := by simp only [q11EdgeS005G020082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-76288155635 : Int) * (-76288155635 : Int) * (4506004304419635973406889 : Int) = (5819882690189982253225 : Int) * 2122735099917 * 2122735099917 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) = N3.frac (5819882690189982253225) (4506004304419635973406889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P03LogY ^ 2) = (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) := pow_two q11EdgeS005G020082P03LogY
  have hBridge10 : (q11EdgeS005G020082P03LogY ^ 2) = N3.frac (5819882690189982253225) (4506004304419635973406889) := hBridge9.trans hBridge8
  have hInt11 : (412255453136725816318560641502321975352317395317816928243288634539707919335320843282531861770539041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1857624846354554047168675734730871550363697984422642540766464569932921762418735748137308148083657113466000223908474752853449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1147246979968041300045956329194342658976482366851870356101232877195165319484438625390625 : Int) * (5819882690189982253225 : Int) * (1857624846354554047168675734730871550363697984422642540766464569932921762418735748137308148083657113466000223908474752853449 : Int) = (6676842840088736881602462369446685566376093911206519971936700489704733742765791305750323571157182633291015625 : Int) * 412255453136725816318560641502321975352317395317816928243288634539707919335320843282531861770539041 * 4506004304419635973406889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P03LogP4 * (q11EdgeS005G020082P03LogY ^ 2)) = N3.frac (6676842840088736881602462369446685566376093911206519971936700489704733742765791305750323571157182633291015625) (1857624846354554047168675734730871550363697984422642540766464569932921762418735748137308148083657113466000223908474752853449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1857624846354554047168675734730871550363697984422642540766464569932921762418735748137308148083657113466000223908474752853449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1857624846354554047168675734730871550363697984422642540766464569932921762418735748137308148083657113466000223908474752853449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6676842840088736881602462369446685566376093911206519971936700489704733742765791305750323571157182633291015625 : Int) * 1857624846354554047168675734730871550363697984422642540766464569932921762418735748137308148083657113466000223908474752853449 = (6676842840088736881602462369446685566376093911206519971936700489704733742765791305750323571157182633291015625 : Int) * 1857624846354554047168675734730871550363697984422642540766464569932921762418735748137308148083657113466000223908474752853449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P03LogP4 * (q11EdgeS005G020082P03LogY ^ 2)) = q11EdgeS005G020082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P03LogY ^ 2) 4 q11EdgeS005G020082P03LogP4 q11EdgeS005G020082P03LogP5 q11EdgeS005G020082P03LogP4_exact hBridge19
theorem q11EdgeS005G020082P03LogP6_exact : (q11EdgeS005G020082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P03LogP6 := by
  have hBridge1 : q11EdgeS005G020082P03LogP6 = N3.frac (38858442070151359488392016797030146055280828704053438218838906698326601246687607775888138189393231847980269745772497295586181640625) (8370465553670485457167487781350742766373670360368350745574453965990726579097842902246268110327507517483768079869838504052095506209982981234664010161) := by simp only [q11EdgeS005G020082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G020082P03LogP5 = N3.frac (6676842840088736881602462369446685566376093911206519971936700489704733742765791305750323571157182633291015625) (1857624846354554047168675734730871550363697984422642540766464569932921762418735748137308148083657113466000223908474752853449) := by simp only [q11EdgeS005G020082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P03LogY = N3.frac (-76288155635) (2122735099917) := by simp only [q11EdgeS005G020082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-76288155635 : Int) * (-76288155635 : Int) * (4506004304419635973406889 : Int) = (5819882690189982253225 : Int) * 2122735099917 * 2122735099917 := by decide +kernel
  have hBridge8 : (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) = N3.frac (5819882690189982253225) (4506004304419635973406889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P03LogY ^ 2) = (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) := pow_two q11EdgeS005G020082P03LogY
  have hBridge10 : (q11EdgeS005G020082P03LogY ^ 2) = N3.frac (5819882690189982253225) (4506004304419635973406889) := hBridge9.trans hBridge8
  have hInt11 : (1857624846354554047168675734730871550363697984422642540766464569932921762418735748137308148083657113466000223908474752853449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8370465553670485457167487781350742766373670360368350745574453965990726579097842902246268110327507517483768079869838504052095506209982981234664010161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6676842840088736881602462369446685566376093911206519971936700489704733742765791305750323571157182633291015625 : Int) * (5819882690189982253225 : Int) * (8370465553670485457167487781350742766373670360368350745574453965990726579097842902246268110327507517483768079869838504052095506209982981234664010161 : Int) = (38858442070151359488392016797030146055280828704053438218838906698326601246687607775888138189393231847980269745772497295586181640625 : Int) * 1857624846354554047168675734730871550363697984422642540766464569932921762418735748137308148083657113466000223908474752853449 * 4506004304419635973406889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G020082P03LogP5 * (q11EdgeS005G020082P03LogY ^ 2)) = N3.frac (38858442070151359488392016797030146055280828704053438218838906698326601246687607775888138189393231847980269745772497295586181640625) (8370465553670485457167487781350742766373670360368350745574453965990726579097842902246268110327507517483768079869838504052095506209982981234664010161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8370465553670485457167487781350742766373670360368350745574453965990726579097842902246268110327507517483768079869838504052095506209982981234664010161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8370465553670485457167487781350742766373670360368350745574453965990726579097842902246268110327507517483768079869838504052095506209982981234664010161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (38858442070151359488392016797030146055280828704053438218838906698326601246687607775888138189393231847980269745772497295586181640625 : Int) * 8370465553670485457167487781350742766373670360368350745574453965990726579097842902246268110327507517483768079869838504052095506209982981234664010161 = (38858442070151359488392016797030146055280828704053438218838906698326601246687607775888138189393231847980269745772497295586181640625 : Int) * 8370465553670485457167487781350742766373670360368350745574453965990726579097842902246268110327507517483768079869838504052095506209982981234664010161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G020082P03LogP5 * (q11EdgeS005G020082P03LogY ^ 2)) = q11EdgeS005G020082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P03LogY ^ 2) 5 q11EdgeS005G020082P03LogP5 q11EdgeS005G020082P03LogP6 q11EdgeS005G020082P03LogP5_exact hBridge19
def q11EdgeS005G020082P03LogPositive : QI := ⟨((-39531948551 : Rat) / 549755813888), ((-19765974275 : Rat) / 274877906944)⟩
theorem q11EdgeS005G020082P03LogPositive_exact : logPos q11EdgeS005G020082P03LogArgument q11EdgeS005G020082P03LogK = q11EdgeS005G020082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G020082P03LogArgument q11EdgeS005G020082P03LogK q11EdgeS005G020082P03LogDown q11EdgeS005G020082P03LogUp q11EdgeS005G020082P03LogY q11EdgeS005G020082P03LogH0 q11EdgeS005G020082P03LogP6 q11EdgeS005G020082P03LogPositive
    q11EdgeS005G020082P03LogDown_exact q11EdgeS005G020082P03LogUp_exact q11EdgeS005G020082P03LogY_exact q11EdgeS005G020082P03LogH0_exact q11EdgeS005G020082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P03LogDown = N3.frac (1023223472141) (1099511627776) := by simp only [q11EdgeS005G020082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P03LogUp = N3.frac (511611736071) (549755813888) := by simp only [q11EdgeS005G020082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P03LogY = N3.frac (-76288155635) (2122735099917) := by simp only [q11EdgeS005G020082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G020082P03LogH0 = N3.frac (5299953422750679263423104198704134090612591653880118774970211755154059407647864498684786133252590246166394672036884150691124) (5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799) := by simp only [q11EdgeS005G020082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082P03LogP6 = N3.frac (38858442070151359488392016797030146055280828704053438218838906698326601246687607775888138189393231847980269745772497295586181640625) (8370465553670485457167487781350742766373670360368350745574453965990726579097842902246268110327507517483768079869838504052095506209982981234664010161) := by simp only [q11EdgeS005G020082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1023223472141 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G020082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2122735099917 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-76288155635 : Int) * 1 < (0 : Int) * 2122735099917 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G020082P03LogY) = N3.frac (76288155635) (2122735099917) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-76288155635) (2122735099917))
  have hInt18 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11245551878343506537273789721747084095650549617640064481351586867618292058253602400794825147909224771916939627556071872615952654749107683 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-76288155635 : Int) * (5299953422750679263423104198704134090612591653880118774970211755154059407647864498684786133252590246166394672036884150691124 : Int) * (11245551878343506537273789721747084095650549617640064481351586867618292058253602400794825147909224771916939627556071872615952654749107683 : Int) = (-404323671573054769449988935965562946822562584581908552737213056866099397492676196151056217340263453466424878847184600548389260525083740 : Int) * 2122735099917 * 5297670858122246727110667836084337384370546103723832431074732292030925026157135281724915829720059175440074712627872443322799 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogH0) = N3.frac (-404323671573054769449988935965562946822562584581908552737213056866099397492676196151056217340263453466424878847184600548389260525083740) (11245551878343506537273789721747084095650549617640064481351586867618292058253602400794825147909224771916939627556071872615952654749107683) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11245551878343506537273789721747084095650549617640064481351586867618292058253602400794825147909224771916939627556071872615952654749107683 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11245551878343506537273789721747084095650549617640064481351586867618292058253602400794825147909224771916939627556071872615952654749107683 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-404323671573054769449988935965562946822562584581908552737213056866099397492676196151056217340263453466424878847184600548389260525083740 : Int) * (11245551878343506537273789721747084095650549617640064481351586867618292058253602400794825147909224771916939627556071872615952654749107683 : Int) = (-808647343146109538899977871931125893645125169163817105474426113732198794985352392302112434680526906932849757694369201096778521050167480 : Int) * 1 * 11245551878343506537273789721747084095650549617640064481351586867618292058253602400794825147909224771916939627556071872615952654749107683 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogH0)) = N3.frac (-808647343146109538899977871931125893645125169163817105474426113732198794985352392302112434680526906932849757694369201096778521050167480) (11245551878343506537273789721747084095650549617640064481351586867618292058253602400794825147909224771916939627556071872615952654749107683) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8370465553670485457167487781350742766373670360368350745574453965990726579097842902246268110327507517483768079869838504052095506209982981234664010161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17768281033422524673014322599349445595400378140174532416831489985060041904776687156818901200916432449719475059448156873253678763747874917654034043633034238256637 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (76288155635 : Int) * (38858442070151359488392016797030146055280828704053438218838906698326601246687607775888138189393231847980269745772497295586181640625 : Int) * (17768281033422524673014322599349445595400378140174532416831489985060041904776687156818901200916432449719475059448156873253678763747874917654034043633034238256637 : Int) = (2964438876381338500657284153303369988052045173806604050195639703195183749967889250232790486542817977434357478774774156988295223555379638671875 : Int) * 2122735099917 * 8370465553670485457167487781350742766373670360368350745574453965990726579097842902246268110327507517483768079869838504052095506209982981234664010161 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G020082P03LogY) * q11EdgeS005G020082P03LogP6) = N3.frac (2964438876381338500657284153303369988052045173806604050195639703195183749967889250232790486542817977434357478774774156988295223555379638671875) (17768281033422524673014322599349445595400378140174532416831489985060041904776687156818901200916432449719475059448156873253678763747874917654034043633034238256637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2122735099917 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-76288155635 : Int) * (-76288155635 : Int) * (4506004304419635973406889 : Int) = (5819882690189982253225 : Int) * 2122735099917 * 2122735099917 := by decide +kernel
  have hBridge37 : (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) = N3.frac (5819882690189982253225) (4506004304419635973406889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G020082P03LogY ^ 2) = (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogY) := pow_two q11EdgeS005G020082P03LogY
  have hBridge39 : (q11EdgeS005G020082P03LogY ^ 2) = N3.frac (5819882690189982253225) (4506004304419635973406889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4506004304419635973406889 - (5819882690189982253225 : Int) * 1) * (4506004304419635973406889 : Int) = (4500184421729445991153664 : Int) * 1 * 4506004304419635973406889 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G020082P03LogY ^ 2)) = N3.frac (4500184421729445991153664) (4506004304419635973406889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (17768281033422524673014322599349445595400378140174532416831489985060041904776687156818901200916432449719475059448156873253678763747874917654034043633034238256637 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4506004304419635973406889 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (17745331807404382724948358011372699449825433608221592428070062544195804487978234955659959675442579382855114102904582188735520097603643300084462546131654868467712 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4500184421729445991153664 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2964438876381338500657284153303369988052045173806604050195639703195183749967889250232790486542817977434357478774774156988295223555379638671875 : Int) * 4506004304419635973406889 * (17745331807404382724948358011372699449825433608221592428070062544195804487978234955659959675442579382855114102904582188735520097603643300084462546131654868467712 : Int) = (2964438876381338500657284153303369988052045173806604050195639703195183749967889250232790486542817977434357478774774156988295223555379638671875 : Int) * 17768281033422524673014322599349445595400378140174532416831489985060041904776687156818901200916432449719475059448156873253678763747874917654034043633034238256637 * (4500184421729445991153664 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G020082P03LogY) * q11EdgeS005G020082P03LogP6) / ((1 : Rat) - (q11EdgeS005G020082P03LogY ^ 2))) = N3.frac (2964438876381338500657284153303369988052045173806604050195639703195183749967889250232790486542817977434357478774774156988295223555379638671875) (17745331807404382724948358011372699449825433608221592428070062544195804487978234955659959675442579382855114102904582188735520097603643300084462546131654868467712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (17745331807404382724948358011372699449825433608221592428070062544195804487978234955659959675442579382855114102904582188735520097603643300084462546131654868467712 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (8872665903702191362474179005686349724912716804110796214035031272097902243989117477829979837721289691427557051452291094367760048801821650042231273065827434233856 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2964438876381338500657284153303369988052045173806604050195639703195183749967889250232790486542817977434357478774774156988295223555379638671875 : Int) * (8872665903702191362474179005686349724912716804110796214035031272097902243989117477829979837721289691427557051452291094367760048801821650042231273065827434233856 : Int) = (2964438876381338500657284153303369988052045173806604050195639703195183749967889250232790486542817977434357478774774156988295223555379638671875 : Int) * 1 * 17745331807404382724948358011372699449825433608221592428070062544195804487978234955659959675442579382855114102904582188735520097603643300084462546131654868467712 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G020082P03LogY) * q11EdgeS005G020082P03LogP6) / ((1 : Rat) - (q11EdgeS005G020082P03LogY ^ 2)))) = N3.frac (2964438876381338500657284153303369988052045173806604050195639703195183749967889250232790486542817977434357478774774156988295223555379638671875) (8872665903702191362474179005686349724912716804110796214035031272097902243989117477829979837721289691427557051452291094367760048801821650042231273065827434233856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G020082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G020082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G020082P03LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G020082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((511611736071 : Int) * 1099511627776 - (1023223472141 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G020082P03LogUp - q11EdgeS005G020082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1023223472141 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1023223472141 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1023223472141 : Int) = (1 : Int) * 1099511627776 * (1023223472141 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082P03LogUp - q11EdgeS005G020082P03LogDown) / q11EdgeS005G020082P03LogDown) = N3.frac (1) (1023223472141) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11245551878343506537273789721747084095650549617640064481351586867618292058253602400794825147909224771916939627556071872615952654749107683 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (8872665903702191362474179005686349724912716804110796214035031272097902243989117477829979837721289691427557051452291094367760048801821650042231273065827434233856 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-808647343146109538899977871931125893645125169163817105474426113732198794985352392302112434680526906932849757694369201096778521050167480 : Int) * 8872665903702191362474179005686349724912716804110796214035031272097902243989117477829979837721289691427557051452291094367760048801821650042231273065827434233856 - (2964438876381338500657284153303369988052045173806604050195639703195183749967889250232790486542817977434357478774774156988295223555379638671875 : Int) * 11245551878343506537273789721747084095650549617640064481351586867618292058253602400794825147909224771916939627556071872615952654749107683) * (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 : Int) = (-49127339380036876020096018446654865622360429901850551820744556502546013329857352977903430076628719745022552558478992853980213820275880998261828356877777988965095 : Int) * 11245551878343506537273789721747084095650549617640064481351586867618292058253602400794825147909224771916939627556071872615952654749107683 * 8872665903702191362474179005686349724912716804110796214035031272097902243989117477829979837721289691427557051452291094367760048801821650042231273065827434233856 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P03LogY) * q11EdgeS005G020082P03LogP6) / ((1 : Rat) - (q11EdgeS005G020082P03LogY ^ 2))))) = N3.frac (-49127339380036876020096018446654865622360429901850551820744556502546013329857352977903430076628719745022552558478992853980213820275880998261828356877777988965095) (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G020082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-49127339380036876020096018446654865622360429901850551820744556502546013329857352977903430076628719745022552558478992853980213820275880998261828356877777988965095 : Int) * 1 + (0 : Int) * 683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912) * (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 : Int) = (-49127339380036876020096018446654865622360429901850551820744556502546013329857352977903430076628719745022552558478992853980213820275880998261828356877777988965095 : Int) * 683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P03LogY) * q11EdgeS005G020082P03LogP6) / ((1 : Rat) - (q11EdgeS005G020082P03LogY ^ 2))))) + ((q11EdgeS005G020082P03LogK : Rat) * L2.lo)) = N3.frac (-49127339380036876020096018446654865622360429901850551820744556502546013329857352977903430076628719745022552558478992853980213820275880998261828356877777988965095) (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11245551878343506537273789721747084095650549617640064481351586867618292058253602400794825147909224771916939627556071872615952654749107683 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (8872665903702191362474179005686349724912716804110796214035031272097902243989117477829979837721289691427557051452291094367760048801821650042231273065827434233856 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-808647343146109538899977871931125893645125169163817105474426113732198794985352392302112434680526906932849757694369201096778521050167480 : Int) * 8872665903702191362474179005686349724912716804110796214035031272097902243989117477829979837721289691427557051452291094367760048801821650042231273065827434233856 + (2964438876381338500657284153303369988052045173806604050195639703195183749967889250232790486542817977434357478774774156988295223555379638671875 : Int) * 11245551878343506537273789721747084095650549617640064481351586867618292058253602400794825147909224771916939627556071872615952654749107683) * (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 : Int) = (-49127339380036875563572431483928736521138670293131573660729599736328989599728838685845132581573775209172817630885024329089162088960660822064363929349313633496345 : Int) * 11245551878343506537273789721747084095650549617640064481351586867618292058253602400794825147909224771916939627556071872615952654749107683 * 8872665903702191362474179005686349724912716804110796214035031272097902243989117477829979837721289691427557051452291094367760048801821650042231273065827434233856 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P03LogY) * q11EdgeS005G020082P03LogP6) / ((1 : Rat) - (q11EdgeS005G020082P03LogY ^ 2))))) = N3.frac (-49127339380036875563572431483928736521138670293131573660729599736328989599728838685845132581573775209172817630885024329089162088960660822064363929349313633496345) (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1023223472141 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-49127339380036875563572431483928736521138670293131573660729599736328989599728838685845132581573775209172817630885024329089162088960660822064363929349313633496345 : Int) * 1023223472141 + (1 : Int) * 683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912) * (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 : Int) = (-49127339379369186350818597631383746026404392667939697639374533724444507438166553406284149424832028942425769159513964871513987317414550432437044373376696392133913 : Int) * 683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 * 1023223472141 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P03LogY) * q11EdgeS005G020082P03LogP6) / ((1 : Rat) - (q11EdgeS005G020082P03LogY ^ 2))))) + ((q11EdgeS005G020082P03LogUp - q11EdgeS005G020082P03LogDown) / q11EdgeS005G020082P03LogDown)) = N3.frac (-49127339379369186350818597631383746026404392667939697639374533724444507438166553406284149424832028942425769159513964871513987317414550432437044373376696392133913) (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G020082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-49127339379369186350818597631383746026404392667939697639374533724444507438166553406284149424832028942425769159513964871513987317414550432437044373376696392133913 : Int) * 1 + (0 : Int) * 683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912) * (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 : Int) = (-49127339379369186350818597631383746026404392667939697639374533724444507438166553406284149424832028942425769159513964871513987317414550432437044373376696392133913 : Int) * 683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P03LogY) * q11EdgeS005G020082P03LogP6) / ((1 : Rat) - (q11EdgeS005G020082P03LogY ^ 2))))) + ((q11EdgeS005G020082P03LogUp - q11EdgeS005G020082P03LogDown) / q11EdgeS005G020082P03LogDown)) + ((q11EdgeS005G020082P03LogK : Rat) * L2.hi)) = N3.frac (-49127339379369186350818597631383746026404392667939697639374533724444507438166553406284149424832028942425769159513964871513987317414550432437044373376696392133913) (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 : Nat) := by decide +kernel
  have hInt114 : (-79063897102 : Int) * 683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 ≤ (-49127339380036876020096018446654865622360429901850551820744556502546013329857352977903430076628719745022552558478992853980213820275880998261828356877777988965095 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-49127339380036876020096018446654865622360429901850551820744556502546013329857352977903430076628719745022552558478992853980213820275880998261828356877777988965095 : Int) * 1099511627776 < ((-79063897102 : Int)+1) * 683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P03LogY) * q11EdgeS005G020082P03LogP6) / ((1 : Rat) - (q11EdgeS005G020082P03LogY ^ 2))))) + ((q11EdgeS005G020082P03LogK : Rat) * L2.lo))) = N3.frac (-79063897102) 1099511627776 := root129_rdn_cert (-79063897102 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 : Nat) := by decide +kernel
  have hInt118 : ((-79063897100 : Int)-1) * 683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 < (-49127339379369186350818597631383746026404392667939697639374533724444507438166553406284149424832028942425769159513964871513987317414550432437044373376696392133913 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-49127339379369186350818597631383746026404392667939697639374533724444507438166553406284149424832028942425769159513964871513987317414550432437044373376696392133913 : Int) * 1099511627776 ≤ (-79063897100 : Int) * 683195274585068734910511783437848928818279193916531308480697407951538472787162045792908447504539306239921892961826414266317523757740267053251808026068712436006912 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P03LogY) * q11EdgeS005G020082P03LogP6) / ((1 : Rat) - (q11EdgeS005G020082P03LogY ^ 2))))) + ((q11EdgeS005G020082P03LogUp - q11EdgeS005G020082P03LogDown) / q11EdgeS005G020082P03LogDown)) + ((q11EdgeS005G020082P03LogK : Rat) * L2.hi))) = N3.frac (-79063897100) 1099511627776 := root129_rup_cert (-79063897100 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G020082P03LogPositive.lo = N3.frac (-39531948551) (549755813888) := by simp only [q11EdgeS005G020082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G020082P03LogPositive.hi = N3.frac (-19765974275) (274877906944) := by simp only [q11EdgeS005G020082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-79063897102 : Int) * 549755813888 = (-39531948551 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G020082P03LogY) * q11EdgeS005G020082P03LogP6) / ((1 : Rat) - (q11EdgeS005G020082P03LogY ^ 2))))) + ((q11EdgeS005G020082P03LogK : Rat) * L2.lo))) = q11EdgeS005G020082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-79063897100 : Int) * 274877906944 = (-19765974275 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G020082P03LogY * q11EdgeS005G020082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G020082P03LogY) * q11EdgeS005G020082P03LogP6) / ((1 : Rat) - (q11EdgeS005G020082P03LogY ^ 2))))) + ((q11EdgeS005G020082P03LogUp - q11EdgeS005G020082P03LogDown) / q11EdgeS005G020082P03LogDown)) + ((q11EdgeS005G020082P03LogK : Rat) * L2.hi))) = q11EdgeS005G020082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G020082P03LogValue : QI := ⟨((-39531948551 : Rat) / 549755813888), ((-19765974275 : Rat) / 274877906944)⟩
theorem q11EdgeS005G020082P03LogValue_exact : logI q11EdgeS005G020082P03LogArgument = q11EdgeS005G020082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G020082P03LogArgument q11EdgeS005G020082P03LogK q11EdgeS005G020082P03LogPositive q11EdgeS005G020082P03LogValue q11EdgeS005G020082P03LogK_exact q11EdgeS005G020082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P03LogArgument = N3.frac (32324076772483023606469520615974990097032161) (34734052957250114296434230005917095626562500) := by simp only [q11EdgeS005G020082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (34734052957250114296434230005917095626562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 34734052957250114296434230005917095626562500 < (32324076772483023606469520615974990097032161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G020082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P03LogPositive.lo = N3.frac (-39531948551) (549755813888) := by simp only [q11EdgeS005G020082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G020082P03LogPositive.hi = N3.frac (-19765974275) (274877906944) := by simp only [q11EdgeS005G020082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G020082P03LogValue.lo = N3.frac (-39531948551) (549755813888) := by simp only [q11EdgeS005G020082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G020082P03LogValue.hi = N3.frac (-19765974275) (274877906944) := by simp only [q11EdgeS005G020082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-39531948551 : Int) * 549755813888 = (-39531948551 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G020082P03LogPositive.lo = q11EdgeS005G020082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-19765974275 : Int) * 274877906944 = (-19765974275 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G020082P03LogPositive.hi = q11EdgeS005G020082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G020082P03AtanMagnitude : Rat := ((457645980369390229627 : Rat) / 1839055258137500000000)
def q11EdgeS005G020082P03AtanReduced : Rat := ((457645980369390229627 : Rat) / 1839055258137500000000)
def q11EdgeS005G020082P03AtanRatio : Rat := ((-8471336659939081492 : Rat) / 7813867012919390229627)
def q11EdgeS005G020082P03AtanDown : Rat := ((-1192026067 : Rat) / 1099511627776)
def q11EdgeS005G020082P03AtanUp : Rat := ((-596013033 : Rat) / 549755813888)
def q11EdgeS005G020082P03AtanIndex : Nat := 1
theorem q11EdgeS005G020082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G020082P03AtanArgument = q11EdgeS005G020082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G020082P03AtanArgument = N3.frac (-457645980369390229627) (1839055258137500000000) := by simp only [q11EdgeS005G020082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1839055258137500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-457645980369390229627 : Int) * 1 < (0 : Int) * 1839055258137500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G020082P03AtanArgument) = N3.frac (457645980369390229627) (1839055258137500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-457645980369390229627) (1839055258137500000000))
  have hBridge8 : q11EdgeS005G020082P03AtanMagnitude = N3.frac (457645980369390229627) (1839055258137500000000) := by simp only [q11EdgeS005G020082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1839055258137500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1839055258137500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (457645980369390229627 : Int) * 1839055258137500000000 = (457645980369390229627 : Int) * 1839055258137500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G020082P03AtanArgument) = q11EdgeS005G020082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G020082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G020082P03AtanMagnitude = q11EdgeS005G020082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G020082P03AtanMagnitude = N3.frac (457645980369390229627) (1839055258137500000000) := by simp only [q11EdgeS005G020082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1839055258137500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (457645980369390229627 : Int) * 1 ≤ (1 : Int) * 1839055258137500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G020082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G020082P03AtanReduced = N3.frac (457645980369390229627) (1839055258137500000000) := by simp only [q11EdgeS005G020082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1839055258137500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1839055258137500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (457645980369390229627 : Int) * 1839055258137500000000 = (457645980369390229627 : Int) * 1839055258137500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082P03AtanMagnitude = q11EdgeS005G020082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G020082P03AtanIndex_exact : atIdx q11EdgeS005G020082P03AtanReduced = q11EdgeS005G020082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G020082P03AtanReduced = N3.frac (457645980369390229627) (1839055258137500000000) := by simp only [q11EdgeS005G020082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1839055258137500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1839055258137500000000 ≤ (457645980369390229627 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G020082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1839055258137500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (457645980369390229627 : Int) * 8 < (3 : Int) * 1839055258137500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G020082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G020082P03AtanIndex]
theorem q11EdgeS005G020082P03AtanRatio_exact : (q11EdgeS005G020082P03AtanReduced - (q11EdgeS005G020082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G020082P03AtanReduced * ((q11EdgeS005G020082P03AtanIndex : Rat) / 4)) = q11EdgeS005G020082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G020082P03AtanReduced = N3.frac (457645980369390229627) (1839055258137500000000) := by simp only [q11EdgeS005G020082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G020082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G020082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G020082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G020082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1839055258137500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1839055258137500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((457645980369390229627 : Int) * 4 - (1 : Int) * 1839055258137500000000) * (1839055258137500000000 : Int) = (-2117834164984770373 : Int) * 1839055258137500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G020082P03AtanReduced - ((q11EdgeS005G020082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2117834164984770373) (1839055258137500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1839055258137500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (457645980369390229627 : Int) * (1 : Int) * (7356221032550000000000 : Int) = (457645980369390229627 : Int) * 1839055258137500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G020082P03AtanReduced * ((q11EdgeS005G020082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (457645980369390229627) (7356221032550000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 7356221032550000000000 + (457645980369390229627 : Int) * 1) * (7356221032550000000000 : Int) = (7813867012919390229627 : Int) * 1 * 7356221032550000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G020082P03AtanReduced * ((q11EdgeS005G020082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7813867012919390229627) (7356221032550000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1839055258137500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7356221032550000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7813867012919390229627 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7813867012919390229627 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-2117834164984770373 : Int) * 7356221032550000000000 * (7813867012919390229627 : Int) = (-8471336659939081492 : Int) * 1839055258137500000000 * (7813867012919390229627 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G020082P03AtanReduced - ((q11EdgeS005G020082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P03AtanReduced * ((q11EdgeS005G020082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-8471336659939081492) (7813867012919390229627) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G020082P03AtanRatio = N3.frac (-8471336659939081492) (7813867012919390229627) := by simp only [q11EdgeS005G020082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (7813867012919390229627 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (7813867012919390229627 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-8471336659939081492 : Int) * 7813867012919390229627 = (-8471336659939081492 : Int) * 7813867012919390229627 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G020082P03AtanReduced - ((q11EdgeS005G020082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G020082P03AtanReduced * ((q11EdgeS005G020082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G020082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G020082P03AtanDown_exact : rdn q11EdgeS005G020082P03AtanRatio = q11EdgeS005G020082P03AtanDown := by
  have hBridge1 : q11EdgeS005G020082P03AtanRatio = N3.frac (-8471336659939081492) (7813867012919390229627) := by simp only [q11EdgeS005G020082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (7813867012919390229627 : Nat) := by decide +kernel
  have hInt3 : (-1192026067 : Int) * 7813867012919390229627 ≤ (-8471336659939081492 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-8471336659939081492 : Int) * 1099511627776 < ((-1192026067 : Int)+1) * 7813867012919390229627 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G020082P03AtanRatio) = N3.frac (-1192026067) 1099511627776 := root129_rdn_cert (-1192026067 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P03AtanDown = N3.frac (-1192026067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-1192026067 : Int) * 1099511627776 = (-1192026067 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G020082P03AtanRatio) = q11EdgeS005G020082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G020082P03AtanUp_exact : rup q11EdgeS005G020082P03AtanRatio = q11EdgeS005G020082P03AtanUp := by
  have hBridge1 : q11EdgeS005G020082P03AtanRatio = N3.frac (-8471336659939081492) (7813867012919390229627) := by simp only [q11EdgeS005G020082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (7813867012919390229627 : Nat) := by decide +kernel
  have hInt3 : ((-1192026066 : Int)-1) * 7813867012919390229627 < (-8471336659939081492 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-8471336659939081492 : Int) * 1099511627776 ≤ (-1192026066 : Int) * 7813867012919390229627 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G020082P03AtanRatio) = N3.frac (-1192026066) 1099511627776 := root129_rup_cert (-1192026066 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G020082P03AtanUp = N3.frac (-596013033) (549755813888) := by simp only [q11EdgeS005G020082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-1192026066 : Int) * 549755813888 = (-596013033 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G020082P03AtanRatio) = q11EdgeS005G020082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G020082P03AtanH0 : Rat := ((8947492322056414322201075868731001558714600416900837610586419081980513442213856531466118518919724064137995706810253673197293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G020082P03AtanH1 : Rat := ((2467063286672594851705867353479446479838633951713367801036570711603733899061023476631689717319757723 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G020082P03AtanH2 : Rat := ((1224423987932846214123171660743336854141016927222021668811173870930685014813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G020082P03AtanH3 : Rat := ((144688529825725199906757508500201068757667229430319 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G020082P03AtanH4 : Rat := ((13298171227425621254371535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G020082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G020082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G020082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G020082P03AtanP1 : Rat := ((1420926144407488489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G020082P03AtanP2 : Rat := ((2019031107860730830964359700667503121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G020082P03AtanP3 : Rat := ((2868894087531328284050268659643850783107988562179074169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G020082P03AtanP4 : Rat := ((4076486614509330094682859651342392082715342557003357079478807816544740641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G020082P03AtanP5 : Rat := ((5792386407883478234436003063959675019353418920593118325669618264724250027181423868697981449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G020082P03AtanP6 : Rat := ((8230553285472212714017654082259121052475277250622392248365967669171922474314082451412952422035377514003040561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G020082P03AtanH6_exact : hsum (-q11EdgeS005G020082P03AtanDown ^ 2) 6 0 = q11EdgeS005G020082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G020082P03AtanDown = N3.frac (-1192026067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1192026067 : Int) * (-1192026067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1420926144407488489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P03AtanDown ^ 2) = (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) := pow_two q11EdgeS005G020082P03AtanDown
  have hBridge8 : (q11EdgeS005G020082P03AtanDown ^ 2) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P03AtanDown ^ 2)) = N3.frac (-1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G020082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G020082P03AtanH5_exact : hsum (-q11EdgeS005G020082P03AtanDown ^ 2) 5 1 = q11EdgeS005G020082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G020082P03AtanDown = N3.frac (-1192026067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1192026067 : Int) * (-1192026067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1420926144407488489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P03AtanDown ^ 2) = (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) := pow_two q11EdgeS005G020082P03AtanDown
  have hBridge8 : (q11EdgeS005G020082P03AtanDown ^ 2) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P03AtanDown ^ 2)) = N3.frac (-1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G020082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1420926144407488489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH6)) = q11EdgeS005G020082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P03AtanDown ^ 2) 5 0 q11EdgeS005G020082P03AtanH6 q11EdgeS005G020082P03AtanH5 q11EdgeS005G020082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2e4b340c52f67274 : q11EdgeS005G020082P03AtanH4 = N3.frac (13298171227425621254371535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P03AtanH4_exact : hsum (-q11EdgeS005G020082P03AtanDown ^ 2) 4 2 = q11EdgeS005G020082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G020082P03AtanDown = N3.frac (-1192026067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1192026067 : Int) * (-1192026067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1420926144407488489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P03AtanDown ^ 2) = (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) := pow_two q11EdgeS005G020082P03AtanDown
  have hBridge8 : (q11EdgeS005G020082P03AtanDown ^ 2) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P03AtanDown ^ 2)) = N3.frac (-1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P03AtanH4 = N3.frac (13298171227425621254371535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e4b340c52f67274
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G020082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1420926144407488489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1420926144407488489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH5) = N3.frac (-1420926144407488489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1420926144407488489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298171227425621254371535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH5)) = N3.frac (13298171227425621254371535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298171227425621254371535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298171227425621254371535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH5)) = q11EdgeS005G020082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P03AtanDown ^ 2) 4 1 q11EdgeS005G020082P03AtanH5 q11EdgeS005G020082P03AtanH4 q11EdgeS005G020082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_090a32aa4dc20971 : q11EdgeS005G020082P03AtanH3 = N3.frac (144688529825725199906757508500201068757667229430319) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P03AtanH3_exact : hsum (-q11EdgeS005G020082P03AtanDown ^ 2) 3 3 = q11EdgeS005G020082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G020082P03AtanDown = N3.frac (-1192026067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1192026067 : Int) * (-1192026067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1420926144407488489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P03AtanDown ^ 2) = (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) := pow_two q11EdgeS005G020082P03AtanDown
  have hBridge8 : (q11EdgeS005G020082P03AtanDown ^ 2) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P03AtanDown ^ 2)) = N3.frac (-1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P03AtanH3 = N3.frac (144688529825725199906757508500201068757667229430319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_090a32aa4dc20971
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P03AtanH4 = N3.frac (13298171227425621254371535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e4b340c52f67274
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1420926144407488489 : Int) * (13298171227425621254371535 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-18895719169856486755705530135741181441760615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH4) = N3.frac (-18895719169856486755705530135741181441760615) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-18895719169856486755705530135741181441760615 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688529825725199906757508500201068757667229430319 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH4)) = N3.frac (144688529825725199906757508500201068757667229430319) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688529825725199906757508500201068757667229430319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688529825725199906757508500201068757667229430319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH4)) = q11EdgeS005G020082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P03AtanDown ^ 2) 3 2 q11EdgeS005G020082P03AtanH4 q11EdgeS005G020082P03AtanH3 q11EdgeS005G020082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f64df1e65c983292 : q11EdgeS005G020082P03AtanH2 = N3.frac (1224423987932846214123171660743336854141016927222021668811173870930685014813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P03AtanH2_exact : hsum (-q11EdgeS005G020082P03AtanDown ^ 2) 2 4 = q11EdgeS005G020082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G020082P03AtanDown = N3.frac (-1192026067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1192026067 : Int) * (-1192026067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1420926144407488489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P03AtanDown ^ 2) = (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) := pow_two q11EdgeS005G020082P03AtanDown
  have hBridge8 : (q11EdgeS005G020082P03AtanDown ^ 2) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P03AtanDown ^ 2)) = N3.frac (-1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P03AtanH2 = N3.frac (1224423987932846214123171660743336854141016927222021668811173870930685014813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f64df1e65c983292
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P03AtanH3 = N3.frac (144688529825725199906757508500201068757667229430319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_090a32aa4dc20971
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1420926144407488489 : Int) * (144688529825725199906757508500201068757667229430319 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-205591714825255610701454301135465485882662556453833419845313020097991 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH3) = N3.frac (-205591714825255610701454301135465485882662556453833419845313020097991) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-205591714825255610701454301135465485882662556453833419845313020097991 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224423987932846214123171660743336854141016927222021668811173870930685014813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH3)) = N3.frac (1224423987932846214123171660743336854141016927222021668811173870930685014813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224423987932846214123171660743336854141016927222021668811173870930685014813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224423987932846214123171660743336854141016927222021668811173870930685014813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH3)) = q11EdgeS005G020082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P03AtanDown ^ 2) 2 3 q11EdgeS005G020082P03AtanH3 q11EdgeS005G020082P03AtanH2 q11EdgeS005G020082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_005f469886ea5b65 : q11EdgeS005G020082P03AtanH1 = N3.frac (2467063286672594851705867353479446479838633951713367801036570711603733899061023476631689717319757723) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P03AtanH1_exact : hsum (-q11EdgeS005G020082P03AtanDown ^ 2) 1 5 = q11EdgeS005G020082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G020082P03AtanDown = N3.frac (-1192026067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1192026067 : Int) * (-1192026067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1420926144407488489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P03AtanDown ^ 2) = (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) := pow_two q11EdgeS005G020082P03AtanDown
  have hBridge8 : (q11EdgeS005G020082P03AtanDown ^ 2) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P03AtanDown ^ 2)) = N3.frac (-1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P03AtanH1 = N3.frac (2467063286672594851705867353479446479838633951713367801036570711603733899061023476631689717319757723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_005f469886ea5b65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P03AtanH2 = N3.frac (1224423987932846214123171660743336854141016927222021668811173870930685014813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f64df1e65c983292
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1420926144407488489 : Int) * (1224423987932846214123171660743336854141016927222021668811173870930685014813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1739816056293460382717146386212527489771608566148252262345430929884215616358644831493091987557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH2) = N3.frac (-1739816056293460382717146386212527489771608566148252262345430929884215616358644831493091987557) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1739816056293460382717146386212527489771608566148252262345430929884215616358644831493091987557 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467063286672594851705867353479446479838633951713367801036570711603733899061023476631689717319757723 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH2)) = N3.frac (2467063286672594851705867353479446479838633951713367801036570711603733899061023476631689717319757723) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467063286672594851705867353479446479838633951713367801036570711603733899061023476631689717319757723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467063286672594851705867353479446479838633951713367801036570711603733899061023476631689717319757723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH2)) = q11EdgeS005G020082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P03AtanDown ^ 2) 1 4 q11EdgeS005G020082P03AtanH2 q11EdgeS005G020082P03AtanH1 q11EdgeS005G020082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d450b954f7abbba0 : q11EdgeS005G020082P03AtanH0 = N3.frac (8947492322056414322201075868731001558714600416900837610586419081980513442213856531466118518919724064137995706810253673197293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P03AtanH0_exact : hsum (-q11EdgeS005G020082P03AtanDown ^ 2) 0 6 = q11EdgeS005G020082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G020082P03AtanDown = N3.frac (-1192026067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1192026067 : Int) * (-1192026067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1420926144407488489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G020082P03AtanDown ^ 2) = (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) := pow_two q11EdgeS005G020082P03AtanDown
  have hBridge8 : (q11EdgeS005G020082P03AtanDown ^ 2) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G020082P03AtanDown ^ 2)) = N3.frac (-1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G020082P03AtanH0 = N3.frac (8947492322056414322201075868731001558714600416900837610586419081980513442213856531466118518919724064137995706810253673197293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d450b954f7abbba0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G020082P03AtanH1 = N3.frac (2467063286672594851705867353479446479838633951713367801036570711603733899061023476631689717319757723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_005f469886ea5b65
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1420926144407488489 : Int) * (2467063286672594851705867353479446479838633951713367801036570711603733899061023476631689717319757723 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3505514723940956684062259434585837830155252421861371815588432830568074498207925602630195953521787408784075316391350547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH1) = N3.frac (-3505514723940956684062259434585837830155252421861371815588432830568074498207925602630195953521787408784075316391350547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3505514723940956684062259434585837830155252421861371815588432830568074498207925602630195953521787408784075316391350547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947492322056414322201075868731001558714600416900837610586419081980513442213856531466118518919724064137995706810253673197293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH1)) = N3.frac (8947492322056414322201075868731001558714600416900837610586419081980513442213856531466118518919724064137995706810253673197293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947492322056414322201075868731001558714600416900837610586419081980513442213856531466118518919724064137995706810253673197293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947492322056414322201075868731001558714600416900837610586419081980513442213856531466118518919724064137995706810253673197293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G020082P03AtanDown ^ 2)) * q11EdgeS005G020082P03AtanH1)) = q11EdgeS005G020082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G020082P03AtanDown ^ 2) 0 5 q11EdgeS005G020082P03AtanH1 q11EdgeS005G020082P03AtanH0 q11EdgeS005G020082P03AtanH1_exact hBridge33
theorem q11EdgeS005G020082P03AtanP0_exact : (q11EdgeS005G020082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G020082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G020082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G020082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f1c320de041630db : q11EdgeS005G020082P03AtanP1 = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P03AtanP1_exact : (q11EdgeS005G020082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G020082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G020082P03AtanP1 = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f1c320de041630db
  have hBridge2 : q11EdgeS005G020082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G020082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G020082P03AtanDown = N3.frac (-1192026067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1192026067 : Int) * (-1192026067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1420926144407488489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P03AtanDown ^ 2) = (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) := pow_two q11EdgeS005G020082P03AtanDown
  have hBridge10 : (q11EdgeS005G020082P03AtanDown ^ 2) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1420926144407488489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1420926144407488489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P03AtanP0 * (q11EdgeS005G020082P03AtanDown ^ 2)) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1420926144407488489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1420926144407488489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P03AtanP0 * (q11EdgeS005G020082P03AtanDown ^ 2)) = q11EdgeS005G020082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P03AtanDown ^ 2) 0 q11EdgeS005G020082P03AtanP0 q11EdgeS005G020082P03AtanP1 q11EdgeS005G020082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_653d3e827c0b02cc : q11EdgeS005G020082P03AtanP2 = N3.frac (2019031107860730830964359700667503121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P03AtanP2_exact : (q11EdgeS005G020082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G020082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G020082P03AtanP2 = N3.frac (2019031107860730830964359700667503121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_653d3e827c0b02cc
  have hBridge2 : q11EdgeS005G020082P03AtanP1 = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f1c320de041630db
  have hBridge3 : q11EdgeS005G020082P03AtanDown = N3.frac (-1192026067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1192026067 : Int) * (-1192026067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1420926144407488489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P03AtanDown ^ 2) = (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) := pow_two q11EdgeS005G020082P03AtanDown
  have hBridge10 : (q11EdgeS005G020082P03AtanDown ^ 2) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1420926144407488489 : Int) * (1420926144407488489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2019031107860730830964359700667503121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P03AtanP1 * (q11EdgeS005G020082P03AtanDown ^ 2)) = N3.frac (2019031107860730830964359700667503121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2019031107860730830964359700667503121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2019031107860730830964359700667503121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P03AtanP1 * (q11EdgeS005G020082P03AtanDown ^ 2)) = q11EdgeS005G020082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P03AtanDown ^ 2) 1 q11EdgeS005G020082P03AtanP1 q11EdgeS005G020082P03AtanP2 q11EdgeS005G020082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e080416ea124cc7a : q11EdgeS005G020082P03AtanP3 = N3.frac (2868894087531328284050268659643850783107988562179074169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P03AtanP3_exact : (q11EdgeS005G020082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G020082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G020082P03AtanP3 = N3.frac (2868894087531328284050268659643850783107988562179074169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e080416ea124cc7a
  have hBridge2 : q11EdgeS005G020082P03AtanP2 = N3.frac (2019031107860730830964359700667503121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_653d3e827c0b02cc
  have hBridge3 : q11EdgeS005G020082P03AtanDown = N3.frac (-1192026067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1192026067 : Int) * (-1192026067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1420926144407488489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P03AtanDown ^ 2) = (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) := pow_two q11EdgeS005G020082P03AtanDown
  have hBridge10 : (q11EdgeS005G020082P03AtanDown ^ 2) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2019031107860730830964359700667503121 : Int) * (1420926144407488489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2868894087531328284050268659643850783107988562179074169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P03AtanP2 * (q11EdgeS005G020082P03AtanDown ^ 2)) = N3.frac (2868894087531328284050268659643850783107988562179074169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2868894087531328284050268659643850783107988562179074169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2868894087531328284050268659643850783107988562179074169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P03AtanP2 * (q11EdgeS005G020082P03AtanDown ^ 2)) = q11EdgeS005G020082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P03AtanDown ^ 2) 2 q11EdgeS005G020082P03AtanP2 q11EdgeS005G020082P03AtanP3 q11EdgeS005G020082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3b31f0f29c5fda02 : q11EdgeS005G020082P03AtanP4 = N3.frac (4076486614509330094682859651342392082715342557003357079478807816544740641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P03AtanP4_exact : (q11EdgeS005G020082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G020082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G020082P03AtanP4 = N3.frac (4076486614509330094682859651342392082715342557003357079478807816544740641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3b31f0f29c5fda02
  have hBridge2 : q11EdgeS005G020082P03AtanP3 = N3.frac (2868894087531328284050268659643850783107988562179074169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e080416ea124cc7a
  have hBridge3 : q11EdgeS005G020082P03AtanDown = N3.frac (-1192026067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1192026067 : Int) * (-1192026067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1420926144407488489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P03AtanDown ^ 2) = (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) := pow_two q11EdgeS005G020082P03AtanDown
  have hBridge10 : (q11EdgeS005G020082P03AtanDown ^ 2) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2868894087531328284050268659643850783107988562179074169 : Int) * (1420926144407488489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4076486614509330094682859651342392082715342557003357079478807816544740641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P03AtanP3 * (q11EdgeS005G020082P03AtanDown ^ 2)) = N3.frac (4076486614509330094682859651342392082715342557003357079478807816544740641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4076486614509330094682859651342392082715342557003357079478807816544740641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4076486614509330094682859651342392082715342557003357079478807816544740641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P03AtanP3 * (q11EdgeS005G020082P03AtanDown ^ 2)) = q11EdgeS005G020082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P03AtanDown ^ 2) 3 q11EdgeS005G020082P03AtanP3 q11EdgeS005G020082P03AtanP4 q11EdgeS005G020082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_82c1ee8225e931c3 : q11EdgeS005G020082P03AtanP5 = N3.frac (5792386407883478234436003063959675019353418920593118325669618264724250027181423868697981449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P03AtanP5_exact : (q11EdgeS005G020082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G020082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G020082P03AtanP5 = N3.frac (5792386407883478234436003063959675019353418920593118325669618264724250027181423868697981449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_82c1ee8225e931c3
  have hBridge2 : q11EdgeS005G020082P03AtanP4 = N3.frac (4076486614509330094682859651342392082715342557003357079478807816544740641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3b31f0f29c5fda02
  have hBridge3 : q11EdgeS005G020082P03AtanDown = N3.frac (-1192026067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1192026067 : Int) * (-1192026067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1420926144407488489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P03AtanDown ^ 2) = (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) := pow_two q11EdgeS005G020082P03AtanDown
  have hBridge10 : (q11EdgeS005G020082P03AtanDown ^ 2) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4076486614509330094682859651342392082715342557003357079478807816544740641 : Int) * (1420926144407488489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5792386407883478234436003063959675019353418920593118325669618264724250027181423868697981449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P03AtanP4 * (q11EdgeS005G020082P03AtanDown ^ 2)) = N3.frac (5792386407883478234436003063959675019353418920593118325669618264724250027181423868697981449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5792386407883478234436003063959675019353418920593118325669618264724250027181423868697981449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5792386407883478234436003063959675019353418920593118325669618264724250027181423868697981449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P03AtanP4 * (q11EdgeS005G020082P03AtanDown ^ 2)) = q11EdgeS005G020082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P03AtanDown ^ 2) 4 q11EdgeS005G020082P03AtanP4 q11EdgeS005G020082P03AtanP5 q11EdgeS005G020082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7718697d56964c4f : q11EdgeS005G020082P03AtanP6 = N3.frac (8230553285472212714017654082259121052475277250622392248365967669171922474314082451412952422035377514003040561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P03AtanP6_exact : (q11EdgeS005G020082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G020082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G020082P03AtanP6 = N3.frac (8230553285472212714017654082259121052475277250622392248365967669171922474314082451412952422035377514003040561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7718697d56964c4f
  have hBridge2 : q11EdgeS005G020082P03AtanP5 = N3.frac (5792386407883478234436003063959675019353418920593118325669618264724250027181423868697981449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_82c1ee8225e931c3
  have hBridge3 : q11EdgeS005G020082P03AtanDown = N3.frac (-1192026067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1192026067 : Int) * (-1192026067 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1420926144407488489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G020082P03AtanDown ^ 2) = (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanDown) := pow_two q11EdgeS005G020082P03AtanDown
  have hBridge10 : (q11EdgeS005G020082P03AtanDown ^ 2) = N3.frac (1420926144407488489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5792386407883478234436003063959675019353418920593118325669618264724250027181423868697981449 : Int) * (1420926144407488489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8230553285472212714017654082259121052475277250622392248365967669171922474314082451412952422035377514003040561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G020082P03AtanP5 * (q11EdgeS005G020082P03AtanDown ^ 2)) = N3.frac (8230553285472212714017654082259121052475277250622392248365967669171922474314082451412952422035377514003040561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8230553285472212714017654082259121052475277250622392248365967669171922474314082451412952422035377514003040561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8230553285472212714017654082259121052475277250622392248365967669171922474314082451412952422035377514003040561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G020082P03AtanP5 * (q11EdgeS005G020082P03AtanDown ^ 2)) = q11EdgeS005G020082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G020082P03AtanDown ^ 2) 5 q11EdgeS005G020082P03AtanP5 q11EdgeS005G020082P03AtanP6 q11EdgeS005G020082P03AtanP5_exact hBridge19
def q11EdgeS005G020082P03AtanSeries : QI := ⟨((-167621642678875380371198924220759487035232878909354772757609313781761707038409076953001779569173189671371946748259499203258922283932695703139491004110769458683 : Rat) / (45045 * 2 ^ 520)), ((-167621642538256216922215054158175439751209236616449655603470118739115068408685299862213131320573767950765055122738412195903664094923342152026386861314724622853 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G020082P03AtanShifted : QI := ⟨((3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G020082P03AtanPositive : QI := ⟨((3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G020082P03AtanValue : QI := ⟨((-268164863067 : Rat) / 1099511627776), ((-268164863065 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b200521aac6d5689 : q11EdgeS005G020082P03AtanSeries.lo = N3.frac (-167621642678875380371198924220759487035232878909354772757609313781761707038409076953001779569173189671371946748259499203258922283932695703139491004110769458683) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_219dbbf2b8c97c36 : q11EdgeS005G020082P03AtanSeries.hi = N3.frac (-167621642538256216922215054158175439751209236616449655603470118739115068408685299862213131320573767950765055122738412195903664094923342152026386861314724622853) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P03AtanSeries_exact : atser q11EdgeS005G020082P03AtanRatio = q11EdgeS005G020082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G020082P03AtanRatio q11EdgeS005G020082P03AtanDown q11EdgeS005G020082P03AtanUp q11EdgeS005G020082P03AtanH0 q11EdgeS005G020082P03AtanP6 q11EdgeS005G020082P03AtanSeries
    q11EdgeS005G020082P03AtanDown_exact q11EdgeS005G020082P03AtanUp_exact q11EdgeS005G020082P03AtanH0_exact q11EdgeS005G020082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P03AtanDown = N3.frac (-1192026067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082P03AtanUp = N3.frac (-596013033) (549755813888) := by simp only [q11EdgeS005G020082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G020082P03AtanH0 = N3.frac (8947492322056414322201075868731001558714600416900837610586419081980513442213856531466118518919724064137995706810253673197293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d450b954f7abbba0
  have hBridge7 : q11EdgeS005G020082P03AtanP6 = N3.frac (8230553285472212714017654082259121052475277250622392248365967669171922474314082451412952422035377514003040561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7718697d56964c4f
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-1192026067 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G020082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-1192026067 : Int) * (8947492322056414322201075868731001558714600416900837610586419081980513442213856531466118518919724064137995706810253673197293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-10665644082173604916615819250972024069005434710434865785953006701906982009162815174105819001863743764899670767651911801333672489836631 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanH0) = N3.frac (-10665644082173604916615819250972024069005434710434865785953006701906982009162815174105819001863743764899670767651911801333672489836631) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G020082P03AtanDown) = N3.frac (1192026067) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1192026067) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1192026067 : Int) * (8230553285472212714017654082259121052475277250622392248365967669171922474314082451412952422035377514003040561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9811034062115369959277859964241834543059005355793983533950971617332163893885524227271500268496955192877281865970303587 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G020082P03AtanDown) * q11EdgeS005G020082P03AtanP6) = N3.frac (9811034062115369959277859964241834543059005355793983533950971617332163893885524227271500268496955192877281865970303587) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (9811034062115369959277859964241834543059005355793983533950971617332163893885524227271500268496955192877281865970303587 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (9811034062115369959277859964241834543059005355793983533950971617332163893885524227271500268496955192877281865970303587 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G020082P03AtanDown) * q11EdgeS005G020082P03AtanP6) / (13 : Rat)) = N3.frac (9811034062115369959277859964241834543059005355793983533950971617332163893885524227271500268496955192877281865970303587) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-10665644082173604916615819250972024069005434710434865785953006701906982009162815174105819001863743764899670767651911801333672489836631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (9811034062115369959277859964241834543059005355793983533950971617332163893885524227271500268496955192877281865970303587 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-167621642678875380371198924220759487035232878909354772757609313781761707038409076953001779569173189671371946748259499203258922283932695703139491004110769458683 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanH0) - (((-q11EdgeS005G020082P03AtanDown) * q11EdgeS005G020082P03AtanP6) / (13 : Rat))) = N3.frac (-167621642678875380371198924220759487035232878909354772757609313781761707038409076953001779569173189671371946748259499203258922283932695703139491004110769458683) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-10665644082173604916615819250972024069005434710434865785953006701906982009162815174105819001863743764899670767651911801333672489836631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (9811034062115369959277859964241834543059005355793983533950971617332163893885524227271500268496955192877281865970303587 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-167621642678875380371198924220759486967242412858895258939813744229565793655010169837349473678892956363260050963632816308267425423248796216499927672936565600773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanH0) + (((-q11EdgeS005G020082P03AtanDown) * q11EdgeS005G020082P03AtanP6) / (13 : Rat))) = N3.frac (-167621642678875380371198924220759486967242412858895258939813744229565793655010169837349473678892956363260050963632816308267425423248796216499927672936565600773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-596013033 : Int) * 1099511627776 - (-1192026067 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G020082P03AtanUp - q11EdgeS005G020082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-167621642678875380371198924220759486967242412858895258939813744229565793655010169837349473678892956363260050963632816308267425423248796216499927672936565600773 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-167621642538256216922215054158175439751209236616449655603470118739115068408685299862213131320573767950765055122738412195903664094923342152026386861314724622853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanH0) + (((-q11EdgeS005G020082P03AtanDown) * q11EdgeS005G020082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P03AtanUp - q11EdgeS005G020082P03AtanDown)) = N3.frac (-167621642538256216922215054158175439751209236616449655603470118739115068408685299862213131320573767950765055122738412195903664094923342152026386861314724622853) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G020082P03AtanSeries.lo = N3.frac (-167621642678875380371198924220759487035232878909354772757609313781761707038409076953001779569173189671371946748259499203258922283932695703139491004110769458683) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b200521aac6d5689
  have hBridge53 : q11EdgeS005G020082P03AtanSeries.hi = N3.frac (-167621642538256216922215054158175439751209236616449655603470118739115068408685299862213131320573767950765055122738412195903664094923342152026386861314724622853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_219dbbf2b8c97c36
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-167621642678875380371198924220759487035232878909354772757609313781761707038409076953001779569173189671371946748259499203258922283932695703139491004110769458683 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-167621642678875380371198924220759487035232878909354772757609313781761707038409076953001779569173189671371946748259499203258922283932695703139491004110769458683 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanH0) - (((-q11EdgeS005G020082P03AtanDown) * q11EdgeS005G020082P03AtanP6) / (13 : Rat))) = q11EdgeS005G020082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-167621642538256216922215054158175439751209236616449655603470118739115068408685299862213131320573767950765055122738412195903664094923342152026386861314724622853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-167621642538256216922215054158175439751209236616449655603470118739115068408685299862213131320573767950765055122738412195903664094923342152026386861314724622853 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G020082P03AtanDown * q11EdgeS005G020082P03AtanH0) + (((-q11EdgeS005G020082P03AtanDown) * q11EdgeS005G020082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G020082P03AtanUp - q11EdgeS005G020082P03AtanDown)) = q11EdgeS005G020082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_050815f270ff0ed5 : q11EdgeS005G020082P03AtanShifted.lo = N3.frac (3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d002e580edf2e0e : q11EdgeS005G020082P03AtanShifted.hi = N3.frac (3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P03AtanShifted_exact : atanS q11EdgeS005G020082P03AtanReduced = q11EdgeS005G020082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G020082P03AtanReduced q11EdgeS005G020082P03AtanRatio q11EdgeS005G020082P03AtanIndex q11EdgeS005G020082P03AtanSeries q11EdgeS005G020082P03AtanShifted
    q11EdgeS005G020082P03AtanIndex_exact q11EdgeS005G020082P03AtanRatio_exact q11EdgeS005G020082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G020082P03AtanSeries.lo = N3.frac (-167621642678875380371198924220759487035232878909354772757609313781761707038409076953001779569173189671371946748259499203258922283932695703139491004110769458683) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b200521aac6d5689
  have hBridge9 : q11EdgeS005G020082P03AtanSeries.hi = N3.frac (-167621642538256216922215054158175439751209236616449655603470118739115068408685299862213131320573767950765055122738412195903664094923342152026386861314724622853) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_219dbbf2b8c97c36
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-167621642678875380371198924220759487035232878909354772757609313781761707038409076953001779569173189671371946748259499203258922283932695703139491004110769458683 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G020082P03AtanSeries.lo) = N3.frac (3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-167621642538256216922215054158175439751209236616449655603470118739115068408685299862213131320573767950765055122738412195903664094923342152026386861314724622853 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G020082P03AtanSeries.hi) = N3.frac (3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G020082P03AtanShifted.lo = N3.frac (3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_050815f270ff0ed5
  have hBridge21 : q11EdgeS005G020082P03AtanShifted.hi = N3.frac (3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d002e580edf2e0e
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G020082P03AtanSeries.lo) = q11EdgeS005G020082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G020082P03AtanSeries.hi) = q11EdgeS005G020082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G020082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_435c5c70ce7105b6 : q11EdgeS005G020082P03AtanPositive.lo = N3.frac (3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be8cfbd944c8d3b7 : q11EdgeS005G020082P03AtanPositive.hi = N3.frac (3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G020082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G020082P03AtanPositive_exact : atanP q11EdgeS005G020082P03AtanMagnitude = q11EdgeS005G020082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G020082P03AtanMagnitude q11EdgeS005G020082P03AtanReduced q11EdgeS005G020082P03AtanShifted q11EdgeS005G020082P03AtanPositive
    q11EdgeS005G020082P03AtanReduced_exact q11EdgeS005G020082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P03AtanMagnitude = N3.frac (457645980369390229627) (1839055258137500000000) := by simp only [q11EdgeS005G020082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1839055258137500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (457645980369390229627 : Int) * 1 ≤ (1 : Int) * 1839055258137500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P03AtanShifted.lo = N3.frac (3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_050815f270ff0ed5
  have hBridge10 : q11EdgeS005G020082P03AtanShifted.hi = N3.frac (3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d002e580edf2e0e
  have hBridge11 : q11EdgeS005G020082P03AtanPositive.lo = N3.frac (3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_435c5c70ce7105b6
  have hBridge12 : q11EdgeS005G020082P03AtanPositive.hi = N3.frac (3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be8cfbd944c8d3b7
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G020082P03AtanShifted.lo = q11EdgeS005G020082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G020082P03AtanShifted.hi = q11EdgeS005G020082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G020082P03AtanValue_exact : atanI q11EdgeS005G020082P03AtanArgument = q11EdgeS005G020082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G020082P03AtanArgument q11EdgeS005G020082P03AtanMagnitude q11EdgeS005G020082P03AtanPositive q11EdgeS005G020082P03AtanValue
    q11EdgeS005G020082P03AtanMagnitude_exact q11EdgeS005G020082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P03AtanArgument = N3.frac (-457645980369390229627) (1839055258137500000000) := by simp only [q11EdgeS005G020082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1839055258137500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-457645980369390229627 : Int) * 1 < (0 : Int) * 1839055258137500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G020082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G020082P03AtanPositive.lo = N3.frac (3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_435c5c70ce7105b6
  have hBridge10 : q11EdgeS005G020082P03AtanPositive.hi = N3.frac (3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be8cfbd944c8d3b7
  have hBridge11 : (-q11EdgeS005G020082P03AtanPositive.hi) = N3.frac (-3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-268164863067 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14341524162396985704136624480847750733561952185176292828341540534322182540372818605880432383896697935175783613061224409428739568940609631340270339833290942472393453416210235392 rfl
  have hInt14 : (-3596221800876243545828494559987823370202849811279645991974995322896425883429462396161560176911876501712305432592309534566146095097946154159392077082026529222237028008319254283 : Int) * 1099511627776 < ((-268164863067 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 403463830871185349337788508512169647597911911224692515885945433266852145532037926591257746985337340710385455591369930432279563170331121668448012693053249527606546583789764607 rfl
  have hBridge15 : (rdn (-q11EdgeS005G020082P03AtanPositive.hi)) = N3.frac (-268164863067) 1099511627776 := root129_rdn_cert (-268164863067 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G020082P03AtanPositive.lo) = N3.frac (-3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-268164863065 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14341524194821557204168349458169180959089024154522854613243452299597037346071077647416628354988761891489816663041994777765499423082852922410361055003096729083924862352937189375 rfl
  have hInt19 : (-3596221800862833057341421741168475286525998217900861194819038967979128345549909804493450145693848734665523168775560313962555361518726468719195537766588899421786951227582972149 : Int) * 1099511627776 ≤ (-268164863065 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 403463798446613849306063531190739422070839941878130730984033667991997339833778885055061775893273384396352405610599562095519709028087830598357297523247462916075137647062810624 rfl
  have hBridge20 : (rup (-q11EdgeS005G020082P03AtanPositive.lo)) = N3.frac (-268164863065) 1099511627776 := root129_rup_cert (-268164863065 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G020082P03AtanValue.lo = N3.frac (-268164863067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G020082P03AtanValue.hi = N3.frac (-268164863065) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-268164863067 : Int) * 1099511627776 = (-268164863067 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G020082P03AtanPositive.hi)) = q11EdgeS005G020082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-268164863065 : Int) * 1099511627776 = (-268164863065 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G020082P03AtanPositive.lo)) = q11EdgeS005G020082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G020082P03 : EV := ⟨⟨((1788522851 : Rat) / 137438953472), ((14308182811 : Rat) / 1099511627776)⟩, ⟨((-39531948551 : Rat) / 1099511627776), ((-19765974275 : Rat) / 549755813888)⟩, ⟨((-268164863067 : Rat) / 1099511627776), ((-268164863065 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G020082P03AtU_exact : edge q11EdgeS005G020082P03U q11EdgeS005G020082Y = q11EdgeS005G020082P03 := by
  refine q11Edge082_exact q11EdgeS005G020082P03U q11EdgeS005G020082Y q11EdgeS005G020082P03LogArgument q11EdgeS005G020082P03AtanArgument q11EdgeS005G020082P03LogValue q11EdgeS005G020082P03AtanValue q11EdgeS005G020082P03
    q11EdgeS005G020082P03LogArgument_exact q11EdgeS005G020082P03AtanArgument_exact q11EdgeS005G020082P03LogValue_exact q11EdgeS005G020082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G020082P03U = N3.frac (-1372937941108170688881) (5893560295547175811250) := by simp only [q11EdgeS005G020082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (5893560295547175811250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-1372937941108170688881 : Int) * 1 < (0 : Int) * 5893560295547175811250 := by decide +kernel
  have hBridge19 : q11EdgeS005G020082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (4714848236437740649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 4714848236437740649 ≤ (4413732619530000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G020082P03LogValue.lo = N3.frac (-39531948551) (549755813888) := by simp only [q11EdgeS005G020082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G020082P03LogValue.hi = N3.frac (-19765974275) (274877906944) := by simp only [q11EdgeS005G020082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-39531948551 : Int) * (1099511627776 : Int) = (-39531948551 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P03LogValue.lo) = N3.frac (-39531948551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-19765974275 : Int) * (549755813888 : Int) = (-19765974275 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P03LogValue.hi) = N3.frac (-19765974275) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G020082P03AtanValue.lo = N3.frac (-268164863067) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G020082P03AtanValue.hi = N3.frac (-268164863065) (1099511627776) := by simp only [q11EdgeS005G020082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-19765974275 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-569521788163 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P03LogValue.hi) - (1 : Rat)) = N3.frac (-569521788163) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5893560295547175811250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3240019036976539460413570416640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1372937941108170688881 : Int) * (-569521788163 : Int) * (3240019036976539460413570416640000 : Int) = (781918071256752956541330661515603 : Int) * 5893560295547175811250 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P03LogValue.hi) - (1 : Rat))) = N3.frac (781918071256752956541330661515603) (3240019036976539460413570416640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (4413732619530000000 : Int) * (-268164863067 : Int) * (40500237962206743255169630208 : Int) = (-9246937527582919217957109375 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G020082Y * q11EdgeS005G020082P03AtanValue.lo) = N3.frac (-9246937527582919217957109375) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3240019036976539460413570416640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3240019036976539460413570416640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((781918071256752956541330661515603 : Int) * 40500237962206743255169630208 + (-9246937527582919217957109375 : Int) * 3240019036976539460413570416640000) * (3240019036976539460413570416640000 : Int) = (42163069050119419104761911515603 : Int) * 3240019036976539460413570416640000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P03AtanValue.lo)) = N3.frac (42163069050119419104761911515603) (3240019036976539460413570416640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-39531948551 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1139043576327 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1139043576327) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5893560295547175811250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6480038073953078920827140833280000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1372937941108170688881 : Int) * (-1139043576327 : Int) * (6480038073953078920827140833280000 : Int) = (1563836142514878851023769493720087 : Int) * 5893560295547175811250 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P03LogValue.lo) - (1 : Rat))) = N3.frac (1563836142514878851023769493720087) (6480038073953078920827140833280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (4413732619530000000 : Int) * (-268164863065 : Int) * (40500237962206743255169630208 : Int) = (-9246937527513954645776953125 : Int) * 4714848236437740649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G020082Y * q11EdgeS005G020082P03AtanValue.hi) = N3.frac (-9246937527513954645776953125) (40500237962206743255169630208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6480038073953078920827140833280000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40500237962206743255169630208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (6480038073953078920827140833280000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1563836142514878851023769493720087 : Int) * 40500237962206743255169630208 + (-9246937527513954645776953125 : Int) * 6480038073953078920827140833280000) * (6480038073953078920827140833280000 : Int) = (84326138112646107699456993720087 : Int) * 6480038073953078920827140833280000 * 40500237962206743255169630208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P03AtanValue.hi)) = N3.frac (84326138112646107699456993720087) (6480038073953078920827140833280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3240019036976539460413570416640000 : Nat) := by decide +kernel
  have hInt79 : (14308182808 : Int) * 3240019036976539460413570416640000 ≤ (42163069050119419104761911515603 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (42163069050119419104761911515603 : Int) * 1099511627776 < ((14308182808 : Int)+1) * 3240019036976539460413570416640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P03AtanValue.lo))) = N3.frac (14308182808) 1099511627776 := root129_rdn_cert (14308182808 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6480038073953078920827140833280000 : Nat) := by decide +kernel
  have hInt83 : ((14308182811 : Int)-1) * 6480038073953078920827140833280000 < (84326138112646107699456993720087 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (84326138112646107699456993720087 : Int) * 1099511627776 ≤ (14308182811 : Int) * 6480038073953078920827140833280000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P03AtanValue.hi))) = N3.frac (14308182811) 1099511627776 := root129_rup_cert (14308182811 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G020082P03.g.lo = N3.frac (1788522851) (137438953472) := by simp only [q11EdgeS005G020082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (14308182808 : Int) * 137438953472 = (1788522851 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P03AtanValue.lo))) = q11EdgeS005G020082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G020082P03.g.hi = N3.frac (14308182811) (1099511627776) := by simp only [q11EdgeS005G020082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (14308182811 : Int) * 1099511627776 = (14308182811 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G020082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G020082Y * q11EdgeS005G020082P03AtanValue.hi))) = q11EdgeS005G020082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G020082P03.l.lo = N3.frac (-39531948551) (1099511627776) := by simp only [q11EdgeS005G020082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-39531948551 : Int) * 1099511627776 = (-39531948551 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P03LogValue.lo) = q11EdgeS005G020082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G020082P03.l.hi = N3.frac (-19765974275) (549755813888) := by simp only [q11EdgeS005G020082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-19765974275 : Int) * 549755813888 = (-19765974275 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G020082P03LogValue.hi) = q11EdgeS005G020082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G020082P03.a.lo = N3.frac (-268164863067) (1099511627776) := by simp only [q11EdgeS005G020082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-268164863067 : Int) * 1099511627776 = (-268164863067 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G020082P03AtanValue.lo = q11EdgeS005G020082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G020082P03.a.hi = N3.frac (-268164863065) (1099511627776) := by simp only [q11EdgeS005G020082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-268164863065 : Int) * 1099511627776 = (-268164863065 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G020082P03AtanValue.hi = q11EdgeS005G020082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G020082P03_exact : edge (q11EdgeS005G020082X - pinnedEdge 3) q11EdgeS005G020082Y = q11EdgeS005G020082P03 := by
  rw [q11EdgeS005G020082P03U_exact]
  exact q11EdgeS005G020082P03AtU_exact

end Li2Lean.P0.Q11Data
end
