/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G034.Coordinates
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

def q11EdgeS005G034082F03U : Rat := ((937530704319927636211869 : Rat) / 276060572069952724405000)
def q11EdgeS005G034082F03LogArgument : Rat := ((886071165272579775526153868363665992668256473161 : Rat) / 76209439451589562229298702971681882604025000000)
def q11EdgeS005G034082F03AtanArgument : Rat := ((937530704319927636211869 : Rat) / 84305063489450000000000)
theorem q11EdgeS005G034082F03U_exact : q11EdgeS005G034082X + frequencyEdge 3 = q11EdgeS005G034082F03U := by
  have hBridge1 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-28681297924906899205631 : Int) * 2 + (7 : Int) * 276060572069952724405000) * (276060572069952724405000 : Int) = (937530704319927636211869 : Int) * 276060572069952724405000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082X + frequencyEdge 3) = N3.frac (937530704319927636211869) (276060572069952724405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G034082F03U = N3.frac (937530704319927636211869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (937530704319927636211869 : Int) * 276060572069952724405000 = (937530704319927636211869 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G034082X + frequencyEdge 3) = q11EdgeS005G034082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G034082F03LogArgument_exact : q11EdgeS005G034082F03U ^ 2 + q11EdgeS005G034082Y ^ 2 = q11EdgeS005G034082F03LogArgument := by
  have hBridge1 : q11EdgeS005G034082F03U = N3.frac (937530704319927636211869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (937530704319927636211869 : Int) * (937530704319927636211869 : Int) * (76209439451589562229298702971681882604025000000 : Int) = (878963821542619580115892565863665992668256473161 : Int) * 276060572069952724405000 * 276060572069952724405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F03U * q11EdgeS005G034082F03U) = N3.frac (878963821542619580115892565863665992668256473161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F03U ^ 2) = (q11EdgeS005G034082F03U * q11EdgeS005G034082F03U) := pow_two q11EdgeS005G034082F03U
  have hBridge8 : (q11EdgeS005G034082F03U ^ 2) = N3.frac (878963821542619580115892565863665992668256473161) (76209439451589562229298702971681882604025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3048377578063582489171948118867275304161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16861012697890000000 : Int) * (16861012697890000000 : Int) * (3048377578063582489171948118867275304161 : Int) = (284293749198407816410452100000000000000 : Int) * 55212114413990544881 * 55212114413990544881 := by decide +kernel
  have hBridge14 : (q11EdgeS005G034082Y * q11EdgeS005G034082Y) = N3.frac (284293749198407816410452100000000000000) (3048377578063582489171948118867275304161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G034082Y ^ 2) = (q11EdgeS005G034082Y * q11EdgeS005G034082Y) := pow_two q11EdgeS005G034082Y
  have hBridge16 : (q11EdgeS005G034082Y ^ 2) = N3.frac (284293749198407816410452100000000000000) (3048377578063582489171948118867275304161) := hBridge15.trans hBridge14
  have hInt17 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3048377578063582489171948118867275304161 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((878963821542619580115892565863665992668256473161 : Int) * 3048377578063582489171948118867275304161 + (284293749198407816410452100000000000000 : Int) * 76209439451589562229298702971681882604025000000) * (76209439451589562229298702971681882604025000000 : Int) = (886071165272579775526153868363665992668256473161 : Int) * 76209439451589562229298702971681882604025000000 * 3048377578063582489171948118867275304161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G034082F03U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = N3.frac (886071165272579775526153868363665992668256473161) (76209439451589562229298702971681882604025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G034082F03LogArgument = N3.frac (886071165272579775526153868363665992668256473161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (886071165272579775526153868363665992668256473161 : Int) * 76209439451589562229298702971681882604025000000 = (886071165272579775526153868363665992668256473161 : Int) * 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G034082F03U ^ 2) + (q11EdgeS005G034082Y ^ 2)) = q11EdgeS005G034082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G034082F03AtanArgument_exact : q11EdgeS005G034082F03U / q11EdgeS005G034082Y = q11EdgeS005G034082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G034082F03U = N3.frac (937530704319927636211869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16861012697890000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (937530704319927636211869 : Int) * 55212114413990544881 * (84305063489450000000000 : Int) = (937530704319927636211869 : Int) * 276060572069952724405000 * (16861012697890000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F03U / q11EdgeS005G034082Y) = N3.frac (937530704319927636211869) (84305063489450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G034082F03AtanArgument = N3.frac (937530704319927636211869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (937530704319927636211869 : Int) * 84305063489450000000000 = (937530704319927636211869 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082F03U / q11EdgeS005G034082Y) = q11EdgeS005G034082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G034082F03LogK : Int := 4
def q11EdgeS005G034082F03LogDown : Rat := ((99873367503 : Rat) / 137438953472)
def q11EdgeS005G034082F03LogUp : Rat := ((798986940025 : Rat) / 1099511627776)
def q11EdgeS005G034082F03LogY : Rat := ((-37565585969 : Rat) / 237312320975)
theorem q11EdgeS005G034082F03LogK_exact : logRed q11EdgeS005G034082F03LogArgument = q11EdgeS005G034082F03LogK := by
  have hBridge1 : q11EdgeS005G034082F03LogArgument = N3.frac (886071165272579775526153868363665992668256473161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (76209439451589562229298702971681882604025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (29567781675617526066338564246795130777429176441 : Int) * 886071165272579775526153868363665992668256473161 + (-343778394807405915860332968948389926901922939658 : Int) * 76209439451589562229298702971681882604025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G034082F03LogArgument.num = (886071165272579775526153868363665992668256473161 : Int) ∧ q11EdgeS005G034082F03LogArgument.den = (76209439451589562229298702971681882604025000000 : Nat) := N3.canonical hInt2 (29567781675617526066338564246795130777429176441) (-343778394807405915860332968948389926901922939658) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 159 ≤ 886071165272579775526153868363665992668256473161 := by decide +kernel
  have hInt6 : (886071165272579775526153868363665992668256473161 : Nat) < 2 ^ (159 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 886071165272579775526153868363665992668256473161 = 159 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 155 ≤ 76209439451589562229298702971681882604025000000 := by decide +kernel
  have hInt9 : (76209439451589562229298702971681882604025000000 : Nat) < 2 ^ (155 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 76209439451589562229298702971681882604025000000 = 155 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1219351031225432995668779247546910121664400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (886071165272579775526153868363665992668256473161 : Int) * 1 * (1219351031225432995668779247546910121664400000000 : Int) = (886071165272579775526153868363665992668256473161 : Int) * 76209439451589562229298702971681882604025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082F03LogArgument / pow2z (4 : Int)) = N3.frac (886071165272579775526153868363665992668256473161) (1219351031225432995668779247546910121664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1219351031225432995668779247546910121664400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (886071165272579775526153868363665992668256473161 : Int) * 3 ≤ (4 : Int) * 1219351031225432995668779247546910121664400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G034082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1219351031225432995668779247546910121664400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1219351031225432995668779247546910121664400000000 ≤ (886071165272579775526153868363665992668256473161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G034082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (159 : Int) - 155 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G034082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G034082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 886071165272579775526153868363665992668256473161 : Int) - (Nat.log2 76209439451589562229298702971681882604025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G034082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G034082F03LogDown_exact : rdn (q11EdgeS005G034082F03LogArgument / pow2z q11EdgeS005G034082F03LogK) = q11EdgeS005G034082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G034082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G034082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F03LogArgument = N3.frac (886071165272579775526153868363665992668256473161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1219351031225432995668779247546910121664400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (886071165272579775526153868363665992668256473161 : Int) * 1 * (1219351031225432995668779247546910121664400000000 : Int) = (886071165272579775526153868363665992668256473161 : Int) * 76209439451589562229298702971681882604025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F03LogArgument / pow2z q11EdgeS005G034082F03LogK) = N3.frac (886071165272579775526153868363665992668256473161) (1219351031225432995668779247546910121664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1219351031225432995668779247546910121664400000000 : Nat) := by decide +kernel
  have hInt17 : (798986940024 : Int) * 1219351031225432995668779247546910121664400000000 ≤ (886071165272579775526153868363665992668256473161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (886071165272579775526153868363665992668256473161 : Int) * 1099511627776 < ((798986940024 : Int)+1) * 1219351031225432995668779247546910121664400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G034082F03LogArgument / pow2z q11EdgeS005G034082F03LogK)) = N3.frac (798986940024) 1099511627776 := root129_rdn_cert (798986940024 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082F03LogDown = N3.frac (99873367503) (137438953472) := by simp only [q11EdgeS005G034082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (798986940024 : Int) * 137438953472 = (99873367503 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G034082F03LogArgument / pow2z q11EdgeS005G034082F03LogK)) = q11EdgeS005G034082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082F03LogUp_exact : rup (q11EdgeS005G034082F03LogArgument / pow2z q11EdgeS005G034082F03LogK) = q11EdgeS005G034082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G034082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G034082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G034082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F03LogArgument = N3.frac (886071165272579775526153868363665992668256473161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (76209439451589562229298702971681882604025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1219351031225432995668779247546910121664400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (886071165272579775526153868363665992668256473161 : Int) * 1 * (1219351031225432995668779247546910121664400000000 : Int) = (886071165272579775526153868363665992668256473161 : Int) * 76209439451589562229298702971681882604025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F03LogArgument / pow2z q11EdgeS005G034082F03LogK) = N3.frac (886071165272579775526153868363665992668256473161) (1219351031225432995668779247546910121664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1219351031225432995668779247546910121664400000000 : Nat) := by decide +kernel
  have hInt17 : ((798986940025 : Int)-1) * 1219351031225432995668779247546910121664400000000 < (886071165272579775526153868363665992668256473161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (886071165272579775526153868363665992668256473161 : Int) * 1099511627776 ≤ (798986940025 : Int) * 1219351031225432995668779247546910121664400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G034082F03LogArgument / pow2z q11EdgeS005G034082F03LogK)) = N3.frac (798986940025) 1099511627776 := root129_rup_cert (798986940025 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G034082F03LogUp = N3.frac (798986940025) (1099511627776) := by simp only [q11EdgeS005G034082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (798986940025 : Int) * 1099511627776 = (798986940025 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G034082F03LogArgument / pow2z q11EdgeS005G034082F03LogK)) = q11EdgeS005G034082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G034082F03LogY_exact : logCoordinate q11EdgeS005G034082F03LogDown = q11EdgeS005G034082F03LogY := by
  have hBridge1 : q11EdgeS005G034082F03LogDown = N3.frac (99873367503) (137438953472) := by simp only [q11EdgeS005G034082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((99873367503 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-37565585969 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G034082F03LogDown - (1 : Rat)) = N3.frac (-37565585969) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((99873367503 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (237312320975 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G034082F03LogDown + (1 : Rat)) = N3.frac (237312320975) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-37565585969 : Int) * 137438953472 * (237312320975 : Int) = (-37565585969 : Int) * 137438953472 * (237312320975 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G034082F03LogDown - (1 : Rat)) / (q11EdgeS005G034082F03LogDown + (1 : Rat))) = N3.frac (-37565585969) (237312320975) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G034082F03LogDown = ((q11EdgeS005G034082F03LogDown - (1 : Rat)) / (q11EdgeS005G034082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G034082F03LogDown = N3.frac (-37565585969) (237312320975) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G034082F03LogY = N3.frac (-37565585969) (237312320975) := by simp only [q11EdgeS005G034082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-37565585969 : Int) * 237312320975 = (-37565585969 : Int) * 237312320975 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G034082F03LogDown = q11EdgeS005G034082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G034082F03LogH0 : Rat := ((395916470051912678078620269974678873911506370147448950359262454115501397116129367785586883400369430764143700507758588 : Rat) / 392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125)
def q11EdgeS005G034082F03LogH1 : Rat := ((2359242141781128109223278213420679867570185581879966123674969041846908125013593999748136019783 : Rat) / 6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125)
def q11EdgeS005G034082F03LogH2 : Rat := ((25208162683580770951412118456245263314155068148821236334125737274434528 : Rat) / 123781276129878314713261415517037488276310325050401310655088860595703125)
def q11EdgeS005G034082F03LogH3 : Rat := ((320235277888885770125631355550241283086994699823 : Rat) / 2197932658062971058013734799877868883595708203125)
def q11EdgeS005G034082F03LogH4 : Rat := ((632189073794704641477524 : Rat) / 5575396630967601070111875)
def q11EdgeS005G034082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082F03LogP1 : Rat := ((1411173249194329668961 : Rat) / 56317137686541424950625)
def q11EdgeS005G034082F03LogP2 : Rat := ((1991409939241681661687341668816491846819521 : Rat) / 3171619997204864441578260894484659283687890625)
def q11EdgeS005G034082F03LogP3 : Rat := ((2810224434437566541005525885645496287443523923443522036642587681 : Rat) / 178616560071974480105716328307413402996118795166524257799551025390625)
def q11EdgeS005G034082F03LogP4 : Rat := ((3965713546110558247374825445135971135598321194394476765478081054124808144923146669441 : Rat) / 10059173406669784328209670426284477458888324702544214770295944370838296743663037261962890625)
def q11EdgeS005G034082F03LogP5 : Rat := ((5596308870238803595761496337539657810230935217253287365168743478116811885522459631199136588867919224920801 : Rat) / 566503853756218202212743524299325550061975782681440074390975531393783878352215588975209420181879386997222900390625)
def q11EdgeS005G034082F03LogP6 : Rat := ((7897361371909940726260648023528467624395909910311238186766093116623907672021313221632917154768933165284774015584195959772957761 : Rat) / 31903875531945268093723299582689764608167526810131381150062896019741772415719262701241221888687386654438889106555767984449863433837890625)
theorem q11EdgeS005G034082F03LogH6_exact : hsum (q11EdgeS005G034082F03LogY ^ 2) 6 0 = q11EdgeS005G034082F03LogH6 := by
  have hBridge1 : q11EdgeS005G034082F03LogY = N3.frac (-37565585969) (237312320975) := by simp only [q11EdgeS005G034082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37565585969 : Int) * (-37565585969 : Int) * (56317137686541424950625 : Int) = (1411173249194329668961 : Int) * 237312320975 * 237312320975 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) = N3.frac (1411173249194329668961) (56317137686541424950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F03LogY ^ 2) = (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) := pow_two q11EdgeS005G034082F03LogY
  have hBridge8 : (q11EdgeS005G034082F03LogY ^ 2) = N3.frac (1411173249194329668961) (56317137686541424950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G034082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G034082F03LogH5_exact : hsum (q11EdgeS005G034082F03LogY ^ 2) 5 1 = q11EdgeS005G034082F03LogH5 := by
  have hBridge1 : q11EdgeS005G034082F03LogY = N3.frac (-37565585969) (237312320975) := by simp only [q11EdgeS005G034082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37565585969 : Int) * (-37565585969 : Int) * (56317137686541424950625 : Int) = (1411173249194329668961 : Int) * 237312320975 * 237312320975 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) = N3.frac (1411173249194329668961) (56317137686541424950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F03LogY ^ 2) = (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) := pow_two q11EdgeS005G034082F03LogY
  have hBridge8 : (q11EdgeS005G034082F03LogY ^ 2) = N3.frac (1411173249194329668961) (56317137686541424950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1411173249194329668961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 56317137686541424950625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH6)) = q11EdgeS005G034082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F03LogY ^ 2) 5 0 q11EdgeS005G034082F03LogH6 q11EdgeS005G034082F03LogH5 q11EdgeS005G034082F03LogH6_exact hBridge32
theorem q11EdgeS005G034082F03LogH4_exact : hsum (q11EdgeS005G034082F03LogY ^ 2) 4 2 = q11EdgeS005G034082F03LogH4 := by
  have hBridge1 : q11EdgeS005G034082F03LogY = N3.frac (-37565585969) (237312320975) := by simp only [q11EdgeS005G034082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37565585969 : Int) * (-37565585969 : Int) * (56317137686541424950625 : Int) = (1411173249194329668961 : Int) * 237312320975 * 237312320975 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) = N3.frac (1411173249194329668961) (56317137686541424950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F03LogY ^ 2) = (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) := pow_two q11EdgeS005G034082F03LogY
  have hBridge8 : (q11EdgeS005G034082F03LogY ^ 2) = N3.frac (1411173249194329668961) (56317137686541424950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F03LogH4 = N3.frac (632189073794704641477524) (5575396630967601070111875) := by simp only [q11EdgeS005G034082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (619488514551955674456875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1411173249194329668961 : Int) * (1 : Int) * (619488514551955674456875 : Int) = (1411173249194329668961 : Int) * 56317137686541424950625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH5) = N3.frac (1411173249194329668961) (619488514551955674456875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (619488514551955674456875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5575396630967601070111875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 619488514551955674456875 + (1411173249194329668961 : Int) * 9) * (5575396630967601070111875 : Int) = (632189073794704641477524 : Int) * 9 * 619488514551955674456875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH5)) = N3.frac (632189073794704641477524) (5575396630967601070111875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5575396630967601070111875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5575396630967601070111875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (632189073794704641477524 : Int) * 5575396630967601070111875 = (632189073794704641477524 : Int) * 5575396630967601070111875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH5)) = q11EdgeS005G034082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F03LogY ^ 2) 4 1 q11EdgeS005G034082F03LogH5 q11EdgeS005G034082F03LogH4 q11EdgeS005G034082F03LogH5_exact hBridge32
theorem q11EdgeS005G034082F03LogH3_exact : hsum (q11EdgeS005G034082F03LogY ^ 2) 3 3 = q11EdgeS005G034082F03LogH3 := by
  have hBridge1 : q11EdgeS005G034082F03LogY = N3.frac (-37565585969) (237312320975) := by simp only [q11EdgeS005G034082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37565585969 : Int) * (-37565585969 : Int) * (56317137686541424950625 : Int) = (1411173249194329668961 : Int) * 237312320975 * 237312320975 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) = N3.frac (1411173249194329668961) (56317137686541424950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F03LogY ^ 2) = (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) := pow_two q11EdgeS005G034082F03LogY
  have hBridge8 : (q11EdgeS005G034082F03LogY ^ 2) = N3.frac (1411173249194329668961) (56317137686541424950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F03LogH3 = N3.frac (320235277888885770125631355550241283086994699823) (2197932658062971058013734799877868883595708203125) := by simp only [q11EdgeS005G034082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F03LogH4 = N3.frac (632189073794704641477524) (5575396630967601070111875) := by simp only [q11EdgeS005G034082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5575396630967601070111875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (313990379723281579716247828553981269085101171875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1411173249194329668961 : Int) * (632189073794704641477524 : Int) * (313990379723281579716247828553981269085101171875 : Int) = (892128309372027201340503856608573428841932564 : Int) * 56317137686541424950625 * 5575396630967601070111875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH4) = N3.frac (892128309372027201340503856608573428841932564) (313990379723281579716247828553981269085101171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (313990379723281579716247828553981269085101171875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2197932658062971058013734799877868883595708203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 313990379723281579716247828553981269085101171875 + (892128309372027201340503856608573428841932564 : Int) * 7) * (2197932658062971058013734799877868883595708203125 : Int) = (320235277888885770125631355550241283086994699823 : Int) * 7 * 313990379723281579716247828553981269085101171875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH4)) = N3.frac (320235277888885770125631355550241283086994699823) (2197932658062971058013734799877868883595708203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2197932658062971058013734799877868883595708203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2197932658062971058013734799877868883595708203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (320235277888885770125631355550241283086994699823 : Int) * 2197932658062971058013734799877868883595708203125 = (320235277888885770125631355550241283086994699823 : Int) * 2197932658062971058013734799877868883595708203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH4)) = q11EdgeS005G034082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F03LogY ^ 2) 3 2 q11EdgeS005G034082F03LogH4 q11EdgeS005G034082F03LogH3 q11EdgeS005G034082F03LogH4_exact hBridge32
theorem q11EdgeS005G034082F03LogH2_exact : hsum (q11EdgeS005G034082F03LogY ^ 2) 2 4 = q11EdgeS005G034082F03LogH2 := by
  have hBridge1 : q11EdgeS005G034082F03LogY = N3.frac (-37565585969) (237312320975) := by simp only [q11EdgeS005G034082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37565585969 : Int) * (-37565585969 : Int) * (56317137686541424950625 : Int) = (1411173249194329668961 : Int) * 237312320975 * 237312320975 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) = N3.frac (1411173249194329668961) (56317137686541424950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F03LogY ^ 2) = (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) := pow_two q11EdgeS005G034082F03LogY
  have hBridge8 : (q11EdgeS005G034082F03LogY ^ 2) = N3.frac (1411173249194329668961) (56317137686541424950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F03LogH2 = N3.frac (25208162683580770951412118456245263314155068148821236334125737274434528) (123781276129878314713261415517037488276310325050401310655088860595703125) := by simp only [q11EdgeS005G034082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F03LogH3 = N3.frac (320235277888885770125631355550241283086994699823) (2197932658062971058013734799877868883595708203125) := by simp only [q11EdgeS005G034082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2197932658062971058013734799877868883595708203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (123781276129878314713261415517037488276310325050401310655088860595703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1411173249194329668961 : Int) * (320235277888885770125631355550241283086994699823 : Int) * (123781276129878314713261415517037488276310325050401310655088860595703125 : Int) = (451907457605108008759835352837765658893003138740974203107965155293903 : Int) * 56317137686541424950625 * 2197932658062971058013734799877868883595708203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH3) = N3.frac (451907457605108008759835352837765658893003138740974203107965155293903) (123781276129878314713261415517037488276310325050401310655088860595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (123781276129878314713261415517037488276310325050401310655088860595703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (123781276129878314713261415517037488276310325050401310655088860595703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 123781276129878314713261415517037488276310325050401310655088860595703125 + (451907457605108008759835352837765658893003138740974203107965155293903 : Int) * 5) * (123781276129878314713261415517037488276310325050401310655088860595703125 : Int) = (25208162683580770951412118456245263314155068148821236334125737274434528 : Int) * 5 * 123781276129878314713261415517037488276310325050401310655088860595703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH3)) = N3.frac (25208162683580770951412118456245263314155068148821236334125737274434528) (123781276129878314713261415517037488276310325050401310655088860595703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (123781276129878314713261415517037488276310325050401310655088860595703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (123781276129878314713261415517037488276310325050401310655088860595703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25208162683580770951412118456245263314155068148821236334125737274434528 : Int) * 123781276129878314713261415517037488276310325050401310655088860595703125 = (25208162683580770951412118456245263314155068148821236334125737274434528 : Int) * 123781276129878314713261415517037488276310325050401310655088860595703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH3)) = q11EdgeS005G034082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F03LogY ^ 2) 2 3 q11EdgeS005G034082F03LogH3 q11EdgeS005G034082F03LogH2 q11EdgeS005G034082F03LogH3_exact hBridge32
theorem q11EdgeS005G034082F03LogH1_exact : hsum (q11EdgeS005G034082F03LogY ^ 2) 1 5 = q11EdgeS005G034082F03LogH1 := by
  have hBridge1 : q11EdgeS005G034082F03LogY = N3.frac (-37565585969) (237312320975) := by simp only [q11EdgeS005G034082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37565585969 : Int) * (-37565585969 : Int) * (56317137686541424950625 : Int) = (1411173249194329668961 : Int) * 237312320975 * 237312320975 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) = N3.frac (1411173249194329668961) (56317137686541424950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F03LogY ^ 2) = (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) := pow_two q11EdgeS005G034082F03LogY
  have hBridge8 : (q11EdgeS005G034082F03LogY ^ 2) = N3.frac (1411173249194329668961) (56317137686541424950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F03LogH1 = N3.frac (2359242141781128109223278213420679867570185581879966123674969041846908125013593999748136019783) (6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125) := by simp only [q11EdgeS005G034082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F03LogH2 = N3.frac (25208162683580770951412118456245263314155068148821236334125737274434528) (123781276129878314713261415517037488276310325050401310655088860595703125) := by simp only [q11EdgeS005G034082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (123781276129878314713261415517037488276310325050401310655088860595703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1411173249194329668961 : Int) * (25208162683580770951412118456245263314155068148821236334125737274434528 : Int) * (6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125 : Int) = (35573084840407929406844344948965574566982575592252511736605892183261577227432392234708285408 : Int) * 56317137686541424950625 * 123781276129878314713261415517037488276310325050401310655088860595703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH2) = N3.frac (35573084840407929406844344948965574566982575592252511736605892183261577227432392234708285408) (6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125 + (35573084840407929406844344948965574566982575592252511736605892183261577227432392234708285408 : Int) * 3) * (6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125 : Int) = (2359242141781128109223278213420679867570185581879966123674969041846908125013593999748136019783 : Int) * 3 * 6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH2)) = N3.frac (2359242141781128109223278213420679867570185581879966123674969041846908125013593999748136019783) (6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2359242141781128109223278213420679867570185581879966123674969041846908125013593999748136019783 : Int) * 6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125 = (2359242141781128109223278213420679867570185581879966123674969041846908125013593999748136019783 : Int) * 6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH2)) = q11EdgeS005G034082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F03LogY ^ 2) 1 4 q11EdgeS005G034082F03LogH2 q11EdgeS005G034082F03LogH1 q11EdgeS005G034082F03LogH2_exact hBridge32
theorem q11EdgeS005G034082F03LogH0_exact : hsum (q11EdgeS005G034082F03LogY ^ 2) 0 6 = q11EdgeS005G034082F03LogH0 := by
  have hBridge1 : q11EdgeS005G034082F03LogY = N3.frac (-37565585969) (237312320975) := by simp only [q11EdgeS005G034082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37565585969 : Int) * (-37565585969 : Int) * (56317137686541424950625 : Int) = (1411173249194329668961 : Int) * 237312320975 * 237312320975 := by decide +kernel
  have hBridge6 : (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) = N3.frac (1411173249194329668961) (56317137686541424950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F03LogY ^ 2) = (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) := pow_two q11EdgeS005G034082F03LogY
  have hBridge8 : (q11EdgeS005G034082F03LogY ^ 2) = N3.frac (1411173249194329668961) (56317137686541424950625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G034082F03LogH0 = N3.frac (395916470051912678078620269974678873911506370147448950359262454115501397116129367785586883400369430764143700507758588) (392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125) := by simp only [q11EdgeS005G034082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G034082F03LogH1 = N3.frac (2359242141781128109223278213420679867570185581879966123674969041846908125013593999748136019783) (6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125) := by simp only [q11EdgeS005G034082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1411173249194329668961 : Int) * (2359242141781128109223278213420679867570185581879966123674969041846908125013593999748136019783 : Int) * (392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125 : Int) = (3329299398853463945189007635246267718557152749210978806316410859609169418043964625766755214327015575068230537055463 : Int) * 56317137686541424950625 * 6971007170822160539449301605415142879009609018863140835815089448990939643358484822540283203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH1) = N3.frac (3329299398853463945189007635246267718557152749210978806316410859609169418043964625766755214327015575068230537055463) (392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125 + (3329299398853463945189007635246267718557152749210978806316410859609169418043964625766755214327015575068230537055463 : Int) * 1) * (392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125 : Int) = (395916470051912678078620269974678873911506370147448950359262454115501397116129367785586883400369430764143700507758588 : Int) * 1 * 392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH1)) = N3.frac (395916470051912678078620269974678873911506370147448950359262454115501397116129367785586883400369430764143700507758588) (392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (395916470051912678078620269974678873911506370147448950359262454115501397116129367785586883400369430764143700507758588 : Int) * 392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125 = (395916470051912678078620269974678873911506370147448950359262454115501397116129367785586883400369430764143700507758588 : Int) * 392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G034082F03LogY ^ 2) * q11EdgeS005G034082F03LogH1)) = q11EdgeS005G034082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G034082F03LogY ^ 2) 0 5 q11EdgeS005G034082F03LogH1 q11EdgeS005G034082F03LogH0 q11EdgeS005G034082F03LogH1_exact hBridge32
theorem q11EdgeS005G034082F03LogP0_exact : (q11EdgeS005G034082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G034082F03LogP0 := by
  have hBridge1 : q11EdgeS005G034082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G034082F03LogP1_exact : (q11EdgeS005G034082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G034082F03LogP1 := by
  have hBridge1 : q11EdgeS005G034082F03LogP1 = N3.frac (1411173249194329668961) (56317137686541424950625) := by simp only [q11EdgeS005G034082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F03LogY = N3.frac (-37565585969) (237312320975) := by simp only [q11EdgeS005G034082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37565585969 : Int) * (-37565585969 : Int) * (56317137686541424950625 : Int) = (1411173249194329668961 : Int) * 237312320975 * 237312320975 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) = N3.frac (1411173249194329668961) (56317137686541424950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F03LogY ^ 2) = (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) := pow_two q11EdgeS005G034082F03LogY
  have hBridge10 : (q11EdgeS005G034082F03LogY ^ 2) = N3.frac (1411173249194329668961) (56317137686541424950625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1411173249194329668961 : Int) * (56317137686541424950625 : Int) = (1411173249194329668961 : Int) * 1 * 56317137686541424950625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F03LogP0 * (q11EdgeS005G034082F03LogY ^ 2)) = N3.frac (1411173249194329668961) (56317137686541424950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1411173249194329668961 : Int) * 56317137686541424950625 = (1411173249194329668961 : Int) * 56317137686541424950625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F03LogP0 * (q11EdgeS005G034082F03LogY ^ 2)) = q11EdgeS005G034082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F03LogY ^ 2) 0 q11EdgeS005G034082F03LogP0 q11EdgeS005G034082F03LogP1 q11EdgeS005G034082F03LogP0_exact hBridge19
theorem q11EdgeS005G034082F03LogP2_exact : (q11EdgeS005G034082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G034082F03LogP2 := by
  have hBridge1 : q11EdgeS005G034082F03LogP2 = N3.frac (1991409939241681661687341668816491846819521) (3171619997204864441578260894484659283687890625) := by simp only [q11EdgeS005G034082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F03LogP1 = N3.frac (1411173249194329668961) (56317137686541424950625) := by simp only [q11EdgeS005G034082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F03LogY = N3.frac (-37565585969) (237312320975) := by simp only [q11EdgeS005G034082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37565585969 : Int) * (-37565585969 : Int) * (56317137686541424950625 : Int) = (1411173249194329668961 : Int) * 237312320975 * 237312320975 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) = N3.frac (1411173249194329668961) (56317137686541424950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F03LogY ^ 2) = (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) := pow_two q11EdgeS005G034082F03LogY
  have hBridge10 : (q11EdgeS005G034082F03LogY ^ 2) = N3.frac (1411173249194329668961) (56317137686541424950625) := hBridge9.trans hBridge8
  have hInt11 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3171619997204864441578260894484659283687890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1411173249194329668961 : Int) * (1411173249194329668961 : Int) * (3171619997204864441578260894484659283687890625 : Int) = (1991409939241681661687341668816491846819521 : Int) * 56317137686541424950625 * 56317137686541424950625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F03LogP1 * (q11EdgeS005G034082F03LogY ^ 2)) = N3.frac (1991409939241681661687341668816491846819521) (3171619997204864441578260894484659283687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3171619997204864441578260894484659283687890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3171619997204864441578260894484659283687890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1991409939241681661687341668816491846819521 : Int) * 3171619997204864441578260894484659283687890625 = (1991409939241681661687341668816491846819521 : Int) * 3171619997204864441578260894484659283687890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F03LogP1 * (q11EdgeS005G034082F03LogY ^ 2)) = q11EdgeS005G034082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F03LogY ^ 2) 1 q11EdgeS005G034082F03LogP1 q11EdgeS005G034082F03LogP2 q11EdgeS005G034082F03LogP1_exact hBridge19
theorem q11EdgeS005G034082F03LogP3_exact : (q11EdgeS005G034082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G034082F03LogP3 := by
  have hBridge1 : q11EdgeS005G034082F03LogP3 = N3.frac (2810224434437566541005525885645496287443523923443522036642587681) (178616560071974480105716328307413402996118795166524257799551025390625) := by simp only [q11EdgeS005G034082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F03LogP2 = N3.frac (1991409939241681661687341668816491846819521) (3171619997204864441578260894484659283687890625) := by simp only [q11EdgeS005G034082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F03LogY = N3.frac (-37565585969) (237312320975) := by simp only [q11EdgeS005G034082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37565585969 : Int) * (-37565585969 : Int) * (56317137686541424950625 : Int) = (1411173249194329668961 : Int) * 237312320975 * 237312320975 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) = N3.frac (1411173249194329668961) (56317137686541424950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F03LogY ^ 2) = (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) := pow_two q11EdgeS005G034082F03LogY
  have hBridge10 : (q11EdgeS005G034082F03LogY ^ 2) = N3.frac (1411173249194329668961) (56317137686541424950625) := hBridge9.trans hBridge8
  have hInt11 : (3171619997204864441578260894484659283687890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (178616560071974480105716328307413402996118795166524257799551025390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1991409939241681661687341668816491846819521 : Int) * (1411173249194329668961 : Int) * (178616560071974480105716328307413402996118795166524257799551025390625 : Int) = (2810224434437566541005525885645496287443523923443522036642587681 : Int) * 3171619997204864441578260894484659283687890625 * 56317137686541424950625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F03LogP2 * (q11EdgeS005G034082F03LogY ^ 2)) = N3.frac (2810224434437566541005525885645496287443523923443522036642587681) (178616560071974480105716328307413402996118795166524257799551025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178616560071974480105716328307413402996118795166524257799551025390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (178616560071974480105716328307413402996118795166524257799551025390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2810224434437566541005525885645496287443523923443522036642587681 : Int) * 178616560071974480105716328307413402996118795166524257799551025390625 = (2810224434437566541005525885645496287443523923443522036642587681 : Int) * 178616560071974480105716328307413402996118795166524257799551025390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F03LogP2 * (q11EdgeS005G034082F03LogY ^ 2)) = q11EdgeS005G034082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F03LogY ^ 2) 2 q11EdgeS005G034082F03LogP2 q11EdgeS005G034082F03LogP3 q11EdgeS005G034082F03LogP2_exact hBridge19
theorem q11EdgeS005G034082F03LogP4_exact : (q11EdgeS005G034082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G034082F03LogP4 := by
  have hBridge1 : q11EdgeS005G034082F03LogP4 = N3.frac (3965713546110558247374825445135971135598321194394476765478081054124808144923146669441) (10059173406669784328209670426284477458888324702544214770295944370838296743663037261962890625) := by simp only [q11EdgeS005G034082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F03LogP3 = N3.frac (2810224434437566541005525885645496287443523923443522036642587681) (178616560071974480105716328307413402996118795166524257799551025390625) := by simp only [q11EdgeS005G034082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F03LogY = N3.frac (-37565585969) (237312320975) := by simp only [q11EdgeS005G034082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37565585969 : Int) * (-37565585969 : Int) * (56317137686541424950625 : Int) = (1411173249194329668961 : Int) * 237312320975 * 237312320975 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) = N3.frac (1411173249194329668961) (56317137686541424950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F03LogY ^ 2) = (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) := pow_two q11EdgeS005G034082F03LogY
  have hBridge10 : (q11EdgeS005G034082F03LogY ^ 2) = N3.frac (1411173249194329668961) (56317137686541424950625) := hBridge9.trans hBridge8
  have hInt11 : (178616560071974480105716328307413402996118795166524257799551025390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10059173406669784328209670426284477458888324702544214770295944370838296743663037261962890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2810224434437566541005525885645496287443523923443522036642587681 : Int) * (1411173249194329668961 : Int) * (10059173406669784328209670426284477458888324702544214770295944370838296743663037261962890625 : Int) = (3965713546110558247374825445135971135598321194394476765478081054124808144923146669441 : Int) * 178616560071974480105716328307413402996118795166524257799551025390625 * 56317137686541424950625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F03LogP3 * (q11EdgeS005G034082F03LogY ^ 2)) = N3.frac (3965713546110558247374825445135971135598321194394476765478081054124808144923146669441) (10059173406669784328209670426284477458888324702544214770295944370838296743663037261962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10059173406669784328209670426284477458888324702544214770295944370838296743663037261962890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10059173406669784328209670426284477458888324702544214770295944370838296743663037261962890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3965713546110558247374825445135971135598321194394476765478081054124808144923146669441 : Int) * 10059173406669784328209670426284477458888324702544214770295944370838296743663037261962890625 = (3965713546110558247374825445135971135598321194394476765478081054124808144923146669441 : Int) * 10059173406669784328209670426284477458888324702544214770295944370838296743663037261962890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F03LogP3 * (q11EdgeS005G034082F03LogY ^ 2)) = q11EdgeS005G034082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F03LogY ^ 2) 3 q11EdgeS005G034082F03LogP3 q11EdgeS005G034082F03LogP4 q11EdgeS005G034082F03LogP3_exact hBridge19
theorem q11EdgeS005G034082F03LogP5_exact : (q11EdgeS005G034082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G034082F03LogP5 := by
  have hBridge1 : q11EdgeS005G034082F03LogP5 = N3.frac (5596308870238803595761496337539657810230935217253287365168743478116811885522459631199136588867919224920801) (566503853756218202212743524299325550061975782681440074390975531393783878352215588975209420181879386997222900390625) := by simp only [q11EdgeS005G034082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F03LogP4 = N3.frac (3965713546110558247374825445135971135598321194394476765478081054124808144923146669441) (10059173406669784328209670426284477458888324702544214770295944370838296743663037261962890625) := by simp only [q11EdgeS005G034082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F03LogY = N3.frac (-37565585969) (237312320975) := by simp only [q11EdgeS005G034082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37565585969 : Int) * (-37565585969 : Int) * (56317137686541424950625 : Int) = (1411173249194329668961 : Int) * 237312320975 * 237312320975 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) = N3.frac (1411173249194329668961) (56317137686541424950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F03LogY ^ 2) = (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) := pow_two q11EdgeS005G034082F03LogY
  have hBridge10 : (q11EdgeS005G034082F03LogY ^ 2) = N3.frac (1411173249194329668961) (56317137686541424950625) := hBridge9.trans hBridge8
  have hInt11 : (10059173406669784328209670426284477458888324702544214770295944370838296743663037261962890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (566503853756218202212743524299325550061975782681440074390975531393783878352215588975209420181879386997222900390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3965713546110558247374825445135971135598321194394476765478081054124808144923146669441 : Int) * (1411173249194329668961 : Int) * (566503853756218202212743524299325550061975782681440074390975531393783878352215588975209420181879386997222900390625 : Int) = (5596308870238803595761496337539657810230935217253287365168743478116811885522459631199136588867919224920801 : Int) * 10059173406669784328209670426284477458888324702544214770295944370838296743663037261962890625 * 56317137686541424950625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F03LogP4 * (q11EdgeS005G034082F03LogY ^ 2)) = N3.frac (5596308870238803595761496337539657810230935217253287365168743478116811885522459631199136588867919224920801) (566503853756218202212743524299325550061975782681440074390975531393783878352215588975209420181879386997222900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (566503853756218202212743524299325550061975782681440074390975531393783878352215588975209420181879386997222900390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (566503853756218202212743524299325550061975782681440074390975531393783878352215588975209420181879386997222900390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5596308870238803595761496337539657810230935217253287365168743478116811885522459631199136588867919224920801 : Int) * 566503853756218202212743524299325550061975782681440074390975531393783878352215588975209420181879386997222900390625 = (5596308870238803595761496337539657810230935217253287365168743478116811885522459631199136588867919224920801 : Int) * 566503853756218202212743524299325550061975782681440074390975531393783878352215588975209420181879386997222900390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F03LogP4 * (q11EdgeS005G034082F03LogY ^ 2)) = q11EdgeS005G034082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F03LogY ^ 2) 4 q11EdgeS005G034082F03LogP4 q11EdgeS005G034082F03LogP5 q11EdgeS005G034082F03LogP4_exact hBridge19
theorem q11EdgeS005G034082F03LogP6_exact : (q11EdgeS005G034082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G034082F03LogP6 := by
  have hBridge1 : q11EdgeS005G034082F03LogP6 = N3.frac (7897361371909940726260648023528467624395909910311238186766093116623907672021313221632917154768933165284774015584195959772957761) (31903875531945268093723299582689764608167526810131381150062896019741772415719262701241221888687386654438889106555767984449863433837890625) := by simp only [q11EdgeS005G034082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G034082F03LogP5 = N3.frac (5596308870238803595761496337539657810230935217253287365168743478116811885522459631199136588867919224920801) (566503853756218202212743524299325550061975782681440074390975531393783878352215588975209420181879386997222900390625) := by simp only [q11EdgeS005G034082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F03LogY = N3.frac (-37565585969) (237312320975) := by simp only [q11EdgeS005G034082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37565585969 : Int) * (-37565585969 : Int) * (56317137686541424950625 : Int) = (1411173249194329668961 : Int) * 237312320975 * 237312320975 := by decide +kernel
  have hBridge8 : (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) = N3.frac (1411173249194329668961) (56317137686541424950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F03LogY ^ 2) = (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) := pow_two q11EdgeS005G034082F03LogY
  have hBridge10 : (q11EdgeS005G034082F03LogY ^ 2) = N3.frac (1411173249194329668961) (56317137686541424950625) := hBridge9.trans hBridge8
  have hInt11 : (566503853756218202212743524299325550061975782681440074390975531393783878352215588975209420181879386997222900390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (31903875531945268093723299582689764608167526810131381150062896019741772415719262701241221888687386654438889106555767984449863433837890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5596308870238803595761496337539657810230935217253287365168743478116811885522459631199136588867919224920801 : Int) * (1411173249194329668961 : Int) * (31903875531945268093723299582689764608167526810131381150062896019741772415719262701241221888687386654438889106555767984449863433837890625 : Int) = (7897361371909940726260648023528467624395909910311238186766093116623907672021313221632917154768933165284774015584195959772957761 : Int) * 566503853756218202212743524299325550061975782681440074390975531393783878352215588975209420181879386997222900390625 * 56317137686541424950625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G034082F03LogP5 * (q11EdgeS005G034082F03LogY ^ 2)) = N3.frac (7897361371909940726260648023528467624395909910311238186766093116623907672021313221632917154768933165284774015584195959772957761) (31903875531945268093723299582689764608167526810131381150062896019741772415719262701241221888687386654438889106555767984449863433837890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31903875531945268093723299582689764608167526810131381150062896019741772415719262701241221888687386654438889106555767984449863433837890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (31903875531945268093723299582689764608167526810131381150062896019741772415719262701241221888687386654438889106555767984449863433837890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7897361371909940726260648023528467624395909910311238186766093116623907672021313221632917154768933165284774015584195959772957761 : Int) * 31903875531945268093723299582689764608167526810131381150062896019741772415719262701241221888687386654438889106555767984449863433837890625 = (7897361371909940726260648023528467624395909910311238186766093116623907672021313221632917154768933165284774015584195959772957761 : Int) * 31903875531945268093723299582689764608167526810131381150062896019741772415719262701241221888687386654438889106555767984449863433837890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G034082F03LogP5 * (q11EdgeS005G034082F03LogY ^ 2)) = q11EdgeS005G034082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F03LogY ^ 2) 5 q11EdgeS005G034082F03LogP5 q11EdgeS005G034082F03LogP6 q11EdgeS005G034082F03LogP5_exact hBridge19
def q11EdgeS005G034082F03LogPositive : QI := ⟨((168590312577 : Rat) / 68719476736), ((2697445001411 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082F03LogPositive_exact : logPos q11EdgeS005G034082F03LogArgument q11EdgeS005G034082F03LogK = q11EdgeS005G034082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G034082F03LogArgument q11EdgeS005G034082F03LogK q11EdgeS005G034082F03LogDown q11EdgeS005G034082F03LogUp q11EdgeS005G034082F03LogY q11EdgeS005G034082F03LogH0 q11EdgeS005G034082F03LogP6 q11EdgeS005G034082F03LogPositive
    q11EdgeS005G034082F03LogDown_exact q11EdgeS005G034082F03LogUp_exact q11EdgeS005G034082F03LogY_exact q11EdgeS005G034082F03LogH0_exact q11EdgeS005G034082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F03LogDown = N3.frac (99873367503) (137438953472) := by simp only [q11EdgeS005G034082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082F03LogUp = N3.frac (798986940025) (1099511627776) := by simp only [q11EdgeS005G034082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082F03LogY = N3.frac (-37565585969) (237312320975) := by simp only [q11EdgeS005G034082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G034082F03LogH0 = N3.frac (395916470051912678078620269974678873911506370147448950359262454115501397116129367785586883400369430764143700507758588) (392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125) := by simp only [q11EdgeS005G034082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G034082F03LogP6 = N3.frac (7897361371909940726260648023528467624395909910311238186766093116623907672021313221632917154768933165284774015584195959772957761) (31903875531945268093723299582689764608167526810131381150062896019741772415719262701241221888687386654438889106555767984449863433837890625) := by simp only [q11EdgeS005G034082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (99873367503 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G034082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (237312320975 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-37565585969 : Int) * 1 < (0 : Int) * 237312320975 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G034082F03LogY) = N3.frac (37565585969) (237312320975) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-37565585969) (237312320975))
  have hInt18 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (93165772652685888590114096206394860040241937461085703904605650623998530399495828587625513483351742148314093243186473846435546875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-37565585969 : Int) * (395916470051912678078620269974678873911506370147448950359262454115501397116129367785586883400369430764143700507758588 : Int) * (93165772652685888590114096206394860040241937461085703904605650623998530399495828587625513483351742148314093243186473846435546875 : Int) = (-14872834192278139601243431492639788691090803846065128750759687155509785588905566442075083227495356897730033544093994189012051772 : Int) * 237312320975 * 392587170653059214133431262339432606192949217398237971552946043255892227698085403159820128186042415189075469970703125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogH0) = N3.frac (-14872834192278139601243431492639788691090803846065128750759687155509785588905566442075083227495356897730033544093994189012051772) (93165772652685888590114096206394860040241937461085703904605650623998530399495828587625513483351742148314093243186473846435546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (93165772652685888590114096206394860040241937461085703904605650623998530399495828587625513483351742148314093243186473846435546875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (93165772652685888590114096206394860040241937461085703904605650623998530399495828587625513483351742148314093243186473846435546875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-14872834192278139601243431492639788691090803846065128750759687155509785588905566442075083227495356897730033544093994189012051772 : Int) * (93165772652685888590114096206394860040241937461085703904605650623998530399495828587625513483351742148314093243186473846435546875 : Int) = (-29745668384556279202486862985279577382181607692130257501519374311019571177811132884150166454990713795460067088187988378024103544 : Int) * 1 * 93165772652685888590114096206394860040241937461085703904605650623998530399495828587625513483351742148314093243186473846435546875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogH0)) = N3.frac (-29745668384556279202486862985279577382181607692130257501519374311019571177811132884150166454990713795460067088187988378024103544) (93165772652685888590114096206394860040241937461085703904605650623998530399495828587625513483351742148314093243186473846435546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (31903875531945268093723299582689764608167526810131381150062896019741772415719262701241221888687386654438889106555767984449863433837890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7571182750583444327990090053403356972540647228937816205403790621675009432134570805647302379749376823172133060177393388663394800005853176116943359375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37565585969 : Int) * (7897361371909940726260648023528467624395909910311238186766093116623907672021313221632917154768933165284774015584195959772957761 : Int) * (7571182750583444327990090053403356972540647228937816205403790621675009432134570805647302379749376823172133060177393388663394800005853176116943359375 : Int) = (296669007544742660078038669229508585263077755427775897651797349066794546694035297827527699937727237150920464649165459084593510492251255409 : Int) * 237312320975 * 31903875531945268093723299582689764608167526810131381150062896019741772415719262701241221888687386654438889106555767984449863433837890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G034082F03LogY) * q11EdgeS005G034082F03LogP6) = N3.frac (296669007544742660078038669229508585263077755427775897651797349066794546694035297827527699937727237150920464649165459084593510492251255409) (7571182750583444327990090053403356972540647228937816205403790621675009432134570805647302379749376823172133060177393388663394800005853176116943359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (237312320975 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-37565585969 : Int) * (-37565585969 : Int) * (56317137686541424950625 : Int) = (1411173249194329668961 : Int) * 237312320975 * 237312320975 := by decide +kernel
  have hBridge37 : (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) = N3.frac (1411173249194329668961) (56317137686541424950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G034082F03LogY ^ 2) = (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogY) := pow_two q11EdgeS005G034082F03LogY
  have hBridge39 : (q11EdgeS005G034082F03LogY ^ 2) = N3.frac (1411173249194329668961) (56317137686541424950625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 56317137686541424950625 - (1411173249194329668961 : Int) * 1) * (56317137686541424950625 : Int) = (54905964437347095281664 : Int) * 1 * 56317137686541424950625 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G034082F03LogY ^ 2)) = N3.frac (54905964437347095281664) (56317137686541424950625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7571182750583444327990090053403356972540647228937816205403790621675009432134570805647302379749376823172133060177393388663394800005853176116943359375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (56317137686541424950625 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7381466955333818111920457190515175430617275072060634002385498570139282787511059328180302240487719605865489445645097700185866240000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (54905964437347095281664 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (296669007544742660078038669229508585263077755427775897651797349066794546694035297827527699937727237150920464649165459084593510492251255409 : Int) * 56317137686541424950625 * (7381466955333818111920457190515175430617275072060634002385498570139282787511059328180302240487719605865489445645097700185866240000000000000000000000 : Int) = (296669007544742660078038669229508585263077755427775897651797349066794546694035297827527699937727237150920464649165459084593510492251255409 : Int) * 7571182750583444327990090053403356972540647228937816205403790621675009432134570805647302379749376823172133060177393388663394800005853176116943359375 * (54905964437347095281664 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G034082F03LogY) * q11EdgeS005G034082F03LogP6) / ((1 : Rat) - (q11EdgeS005G034082F03LogY ^ 2))) = N3.frac (296669007544742660078038669229508585263077755427775897651797349066794546694035297827527699937727237150920464649165459084593510492251255409) (7381466955333818111920457190515175430617275072060634002385498570139282787511059328180302240487719605865489445645097700185866240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7381466955333818111920457190515175430617275072060634002385498570139282787511059328180302240487719605865489445645097700185866240000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3690733477666909055960228595257587715308637536030317001192749285069641393755529664090151120243859802932744722822548850092933120000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (296669007544742660078038669229508585263077755427775897651797349066794546694035297827527699937727237150920464649165459084593510492251255409 : Int) * (3690733477666909055960228595257587715308637536030317001192749285069641393755529664090151120243859802932744722822548850092933120000000000000000000000 : Int) = (296669007544742660078038669229508585263077755427775897651797349066794546694035297827527699937727237150920464649165459084593510492251255409 : Int) * 1 * 7381466955333818111920457190515175430617275072060634002385498570139282787511059328180302240487719605865489445645097700185866240000000000000000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G034082F03LogY) * q11EdgeS005G034082F03LogP6) / ((1 : Rat) - (q11EdgeS005G034082F03LogY ^ 2)))) = N3.frac (296669007544742660078038669229508585263077755427775897651797349066794546694035297827527699937727237150920464649165459084593510492251255409) (3690733477666909055960228595257587715308637536030317001192749285069641393755529664090151120243859802932744722822548850092933120000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G034082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G034082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G034082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G034082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((798986940025 : Int) * 137438953472 - (99873367503 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G034082F03LogUp - q11EdgeS005G034082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (798986940024 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (99873367503 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (798986940024 : Int) = (1 : Int) * 1099511627776 * (99873367503 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082F03LogUp - q11EdgeS005G034082F03LogDown) / q11EdgeS005G034082F03LogDown) = N3.frac (1) (798986940024) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (93165772652685888590114096206394860040241937461085703904605650623998530399495828587625513483351742148314093243186473846435546875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3690733477666909055960228595257587715308637536030317001192749285069641393755529664090151120243859802932744722822548850092933120000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (24358840952601599769337508728700078921037007737800092207872145281459633198786495782994997393609474699356115170628822410613358592000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-29745668384556279202486862985279577382181607692130257501519374311019571177811132884150166454990713795460067088187988378024103544 : Int) * 3690733477666909055960228595257587715308637536030317001192749285069641393755529664090151120243859802932744722822548850092933120000000000000000000000 - (296669007544742660078038669229508585263077755427775897651797349066794546694035297827527699937727237150920464649165459084593510492251255409 : Int) * 93165772652685888590114096206394860040241937461085703904605650623998530399495828587625513483351742148314093243186473846435546875) * (24358840952601599769337508728700078921037007737800092207872145281459633198786495782994997393609474699356115170628822410613358592000000000000000000000 : Int) = (-7777212432851191102476291664262193946655653330435574005093680639316141877337628054070200259665347236378253202248567710135919114096990976179266764829 : Int) * 93165772652685888590114096206394860040241937461085703904605650623998530399495828587625513483351742148314093243186473846435546875 * 3690733477666909055960228595257587715308637536030317001192749285069641393755529664090151120243859802932744722822548850092933120000000000000000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082F03LogY) * q11EdgeS005G034082F03LogP6) / ((1 : Rat) - (q11EdgeS005G034082F03LogY ^ 2))))) = N3.frac (-7777212432851191102476291664262193946655653330435574005093680639316141877337628054070200259665347236378253202248567710135919114096990976179266764829) (24358840952601599769337508728700078921037007737800092207872145281459633198786495782994997393609474699356115170628822410613358592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G034082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (24358840952601599769337508728700078921037007737800092207872145281459633198786495782994997393609474699356115170628822410613358592000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (24358840952601599769337508728700078921037007737800092207872145281459633198786495782994997393609474699356115170628822410613358592000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-7777212432851191102476291664262193946655653330435574005093680639316141877337628054070200259665347236378253202248567710135919114096990976179266764829 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 24358840952601599769337508728700078921037007737800092207872145281459633198786495782994997393609474699356115170628822410613358592000000000000000000000) * (24358840952601599769337508728700078921037007737800092207872145281459633198786495782994997393609474699356115170628822410613358592000000000000000000000 : Int) = (59759835279164534008919462165716733749704941024471226498413707923172458556165291301748616730806880410292966378832952451969262060074254870024795078627 : Int) * 24358840952601599769337508728700078921037007737800092207872145281459633198786495782994997393609474699356115170628822410613358592000000000000000000000 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082F03LogY) * q11EdgeS005G034082F03LogP6) / ((1 : Rat) - (q11EdgeS005G034082F03LogY ^ 2))))) + ((q11EdgeS005G034082F03LogK : Rat) * L2.lo)) = N3.frac (59759835279164534008919462165716733749704941024471226498413707923172458556165291301748616730806880410292966378832952451969262060074254870024795078627) (24358840952601599769337508728700078921037007737800092207872145281459633198786495782994997393609474699356115170628822410613358592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (93165772652685888590114096206394860040241937461085703904605650623998530399495828587625513483351742148314093243186473846435546875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3690733477666909055960228595257587715308637536030317001192749285069641393755529664090151120243859802932744722822548850092933120000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-29745668384556279202486862985279577382181607692130257501519374311019571177811132884150166454990713795460067088187988378024103544 : Int) * 3690733477666909055960228595257587715308637536030317001192749285069641393755529664090151120243859802932744722822548850092933120000000000000000000000 + (296669007544742660078038669229508585263077755427775897651797349066794546694035297827527699937727237150920464649165459084593510492251255409 : Int) * 93165772652685888590114096206394860040241937461085703904605650623998530399495828587625513483351742148314093243186473846435546875) * (121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000 : Int) = (-38886062144675801014428442756160417564130700024814738167235193951562084348279700188544671641709907986001268359282087883834675270901783188407750967151 : Int) * 93165772652685888590114096206394860040241937461085703904605650623998530399495828587625513483351742148314093243186473846435546875 * 3690733477666909055960228595257587715308637536030317001192749285069641393755529664090151120243859802932744722822548850092933120000000000000000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082F03LogY) * q11EdgeS005G034082F03LogP6) / ((1 : Rat) - (q11EdgeS005G034082F03LogY ^ 2))))) = N3.frac (-38886062144675801014428442756160417564130700024814738167235193951562084348279700188544671641709907986001268359282087883834675270901783188407750967151) (121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (798986940024 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-38886062144675801014428442756160417564130700024814738167235193951562084348279700188544671641709907986001268359282087883834675270901783188407750967151 : Int) * 798986940024 + (1 : Int) * 121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000) * (121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000 : Int) = (-38886062144523365225228497210234612005229723419125086218540702381686495482296128500614044442215708576208429207666227384019292230901783188407750967151 : Int) * 121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000 * 798986940024 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082F03LogY) * q11EdgeS005G034082F03LogP6) / ((1 : Rat) - (q11EdgeS005G034082F03LogY ^ 2))))) + ((q11EdgeS005G034082F03LogUp - q11EdgeS005G034082F03LogDown) / q11EdgeS005G034082F03LogDown)) = N3.frac (-38886062144523365225228497210234612005229723419125086218540702381686495482296128500614044442215708576208429207666227384019292230901783188407750967151) (121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G034082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-38886062144523365225228497210234612005229723419125086218540702381686495482296128500614044442215708576208429207666227384019292230901783188407750967151 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000) * (121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000 : Int) = (298799176415555260332237448758712058471959998529982917877416980585512508529375911184109233174121159572807568645613562920493735943367022490824825421969 : Int) * 121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082F03LogY) * q11EdgeS005G034082F03LogP6) / ((1 : Rat) - (q11EdgeS005G034082F03LogY ^ 2))))) + ((q11EdgeS005G034082F03LogUp - q11EdgeS005G034082F03LogDown) / q11EdgeS005G034082F03LogDown)) + ((q11EdgeS005G034082F03LogK : Rat) * L2.hi)) = N3.frac (298799176415555260332237448758712058471959998529982917877416980585512508529375911184109233174121159572807568645613562920493735943367022490824825421969) (121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (24358840952601599769337508728700078921037007737800092207872145281459633198786495782994997393609474699356115170628822410613358592000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2697445001232 : Int) * 24358840952601599769337508728700078921037007737800092207872145281459633198786495782994997393609474699356115170628822410613358592000000000000000000000 ≤ (59759835279164534008919462165716733749704941024471226498413707923172458556165291301748616730806880410292966378832952451969262060074254870024795078627 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (59759835279164534008919462165716733749704941024471226498413707923172458556165291301748616730806880410292966378832952451969262060074254870024795078627 : Int) * 1099511627776 < ((2697445001232 : Int)+1) * 24358840952601599769337508728700078921037007737800092207872145281459633198786495782994997393609474699356115170628822410613358592000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082F03LogY) * q11EdgeS005G034082F03LogP6) / ((1 : Rat) - (q11EdgeS005G034082F03LogY ^ 2))))) + ((q11EdgeS005G034082F03LogK : Rat) * L2.lo))) = N3.frac (2697445001232) 1099511627776 := root129_rdn_cert (2697445001232 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2697445001411 : Int)-1) * 121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000 < (298799176415555260332237448758712058471959998529982917877416980585512508529375911184109233174121159572807568645613562920493735943367022490824825421969 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (298799176415555260332237448758712058471959998529982917877416980585512508529375911184109233174121159572807568645613562920493735943367022490824825421969 : Int) * 1099511627776 ≤ (2697445001411 : Int) * 121794204763007998846687543643500394605185038689000461039360726407298165993932478914974986968047373496780575853144112053066792960000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082F03LogY) * q11EdgeS005G034082F03LogP6) / ((1 : Rat) - (q11EdgeS005G034082F03LogY ^ 2))))) + ((q11EdgeS005G034082F03LogUp - q11EdgeS005G034082F03LogDown) / q11EdgeS005G034082F03LogDown)) + ((q11EdgeS005G034082F03LogK : Rat) * L2.hi))) = N3.frac (2697445001411) 1099511627776 := root129_rup_cert (2697445001411 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G034082F03LogPositive.lo = N3.frac (168590312577) (68719476736) := by simp only [q11EdgeS005G034082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G034082F03LogPositive.hi = N3.frac (2697445001411) (1099511627776) := by simp only [q11EdgeS005G034082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2697445001232 : Int) * 68719476736 = (168590312577 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G034082F03LogY) * q11EdgeS005G034082F03LogP6) / ((1 : Rat) - (q11EdgeS005G034082F03LogY ^ 2))))) + ((q11EdgeS005G034082F03LogK : Rat) * L2.lo))) = q11EdgeS005G034082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2697445001411 : Int) * 1099511627776 = (2697445001411 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G034082F03LogY * q11EdgeS005G034082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G034082F03LogY) * q11EdgeS005G034082F03LogP6) / ((1 : Rat) - (q11EdgeS005G034082F03LogY ^ 2))))) + ((q11EdgeS005G034082F03LogUp - q11EdgeS005G034082F03LogDown) / q11EdgeS005G034082F03LogDown)) + ((q11EdgeS005G034082F03LogK : Rat) * L2.hi))) = q11EdgeS005G034082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G034082F03LogValue : QI := ⟨((168590312577 : Rat) / 68719476736), ((2697445001411 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G034082F03LogValue_exact : logI q11EdgeS005G034082F03LogArgument = q11EdgeS005G034082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G034082F03LogArgument q11EdgeS005G034082F03LogK q11EdgeS005G034082F03LogPositive q11EdgeS005G034082F03LogValue q11EdgeS005G034082F03LogK_exact q11EdgeS005G034082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F03LogArgument = N3.frac (886071165272579775526153868363665992668256473161) (76209439451589562229298702971681882604025000000) := by simp only [q11EdgeS005G034082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (76209439451589562229298702971681882604025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 76209439451589562229298702971681882604025000000 < (886071165272579775526153868363665992668256473161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G034082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082F03LogPositive.lo = N3.frac (168590312577) (68719476736) := by simp only [q11EdgeS005G034082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G034082F03LogPositive.hi = N3.frac (2697445001411) (1099511627776) := by simp only [q11EdgeS005G034082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G034082F03LogValue.lo = N3.frac (168590312577) (68719476736) := by simp only [q11EdgeS005G034082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G034082F03LogValue.hi = N3.frac (2697445001411) (1099511627776) := by simp only [q11EdgeS005G034082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (168590312577 : Int) * 68719476736 = (168590312577 : Int) * 68719476736 := by decide +kernel
  have hBridge16 : q11EdgeS005G034082F03LogPositive.lo = q11EdgeS005G034082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2697445001411 : Int) * 1099511627776 = (2697445001411 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G034082F03LogPositive.hi = q11EdgeS005G034082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G034082F03AtanMagnitude : Rat := ((937530704319927636211869 : Rat) / 84305063489450000000000)
def q11EdgeS005G034082F03AtanReduced : Rat := ((84305063489450000000000 : Rat) / 937530704319927636211869)
def q11EdgeS005G034082F03AtanRatio : Rat := ((84305063489450000000000 : Rat) / 937530704319927636211869)
def q11EdgeS005G034082F03AtanDown : Rat := ((24717696487 : Rat) / 274877906944)
def q11EdgeS005G034082F03AtanUp : Rat := ((98870785949 : Rat) / 1099511627776)
def q11EdgeS005G034082F03AtanIndex : Nat := 0
theorem q11EdgeS005G034082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G034082F03AtanArgument = q11EdgeS005G034082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G034082F03AtanArgument = N3.frac (937530704319927636211869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 84305063489450000000000 ≤ (937530704319927636211869 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G034082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G034082F03AtanMagnitude = N3.frac (937530704319927636211869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (937530704319927636211869 : Int) * 84305063489450000000000 = (937530704319927636211869 : Int) * 84305063489450000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G034082F03AtanArgument = q11EdgeS005G034082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G034082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G034082F03AtanMagnitude = q11EdgeS005G034082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G034082F03AtanMagnitude = N3.frac (937530704319927636211869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 84305063489450000000000 < (937530704319927636211869 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G034082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (84305063489450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (937530704319927636211869 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (937530704319927636211869 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 84305063489450000000000 * (937530704319927636211869 : Int) = (84305063489450000000000 : Int) * 1 * (937530704319927636211869 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G034082F03AtanMagnitude) = N3.frac (84305063489450000000000) (937530704319927636211869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G034082F03AtanReduced = N3.frac (84305063489450000000000) (937530704319927636211869) := by simp only [q11EdgeS005G034082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (937530704319927636211869 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (937530704319927636211869 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (84305063489450000000000 : Int) * 937530704319927636211869 = (84305063489450000000000 : Int) * 937530704319927636211869 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G034082F03AtanMagnitude) = q11EdgeS005G034082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G034082F03AtanIndex_exact : atIdx q11EdgeS005G034082F03AtanReduced = q11EdgeS005G034082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G034082F03AtanReduced = N3.frac (84305063489450000000000) (937530704319927636211869) := by simp only [q11EdgeS005G034082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (937530704319927636211869 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (84305063489450000000000 : Int) * 8 < (1 : Int) * 937530704319927636211869 := by decide +kernel
  have hBridge13 : q11EdgeS005G034082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G034082F03AtanIndex]
theorem q11EdgeS005G034082F03AtanRatio_exact : (q11EdgeS005G034082F03AtanReduced - (q11EdgeS005G034082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G034082F03AtanReduced * ((q11EdgeS005G034082F03AtanIndex : Rat) / 4)) = q11EdgeS005G034082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G034082F03AtanReduced = N3.frac (84305063489450000000000) (937530704319927636211869) := by simp only [q11EdgeS005G034082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G034082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G034082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G034082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G034082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (937530704319927636211869 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (937530704319927636211869 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((84305063489450000000000 : Int) * 1 - (0 : Int) * 937530704319927636211869) * (937530704319927636211869 : Int) = (84305063489450000000000 : Int) * 937530704319927636211869 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G034082F03AtanReduced - ((q11EdgeS005G034082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (84305063489450000000000) (937530704319927636211869) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (937530704319927636211869 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (84305063489450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 937530704319927636211869 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G034082F03AtanReduced * ((q11EdgeS005G034082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G034082F03AtanReduced * ((q11EdgeS005G034082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (937530704319927636211869 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (937530704319927636211869 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (84305063489450000000000 : Int) * 1 * (937530704319927636211869 : Int) = (84305063489450000000000 : Int) * 937530704319927636211869 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G034082F03AtanReduced - ((q11EdgeS005G034082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082F03AtanReduced * ((q11EdgeS005G034082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (84305063489450000000000) (937530704319927636211869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G034082F03AtanRatio = N3.frac (84305063489450000000000) (937530704319927636211869) := by simp only [q11EdgeS005G034082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (937530704319927636211869 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (937530704319927636211869 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (84305063489450000000000 : Int) * 937530704319927636211869 = (84305063489450000000000 : Int) * 937530704319927636211869 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G034082F03AtanReduced - ((q11EdgeS005G034082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G034082F03AtanReduced * ((q11EdgeS005G034082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G034082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G034082F03AtanDown_exact : rdn q11EdgeS005G034082F03AtanRatio = q11EdgeS005G034082F03AtanDown := by
  have hBridge1 : q11EdgeS005G034082F03AtanRatio = N3.frac (84305063489450000000000) (937530704319927636211869) := by simp only [q11EdgeS005G034082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (937530704319927636211869 : Nat) := by decide +kernel
  have hInt3 : (98870785948 : Int) * 937530704319927636211869 ≤ (84305063489450000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (84305063489450000000000 : Int) * 1099511627776 < ((98870785948 : Int)+1) * 937530704319927636211869 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G034082F03AtanRatio) = N3.frac (98870785948) 1099511627776 := root129_rdn_cert (98870785948 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082F03AtanDown = N3.frac (24717696487) (274877906944) := by simp only [q11EdgeS005G034082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (98870785948 : Int) * 274877906944 = (24717696487 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G034082F03AtanRatio) = q11EdgeS005G034082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G034082F03AtanUp_exact : rup q11EdgeS005G034082F03AtanRatio = q11EdgeS005G034082F03AtanUp := by
  have hBridge1 : q11EdgeS005G034082F03AtanRatio = N3.frac (84305063489450000000000) (937530704319927636211869) := by simp only [q11EdgeS005G034082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (937530704319927636211869 : Nat) := by decide +kernel
  have hInt3 : ((98870785949 : Int)-1) * 937530704319927636211869 < (84305063489450000000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (84305063489450000000000 : Int) * 1099511627776 ≤ (98870785949 : Int) * 937530704319927636211869 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G034082F03AtanRatio) = N3.frac (98870785949) 1099511627776 := root129_rup_cert (98870785949 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G034082F03AtanUp = N3.frac (98870785949) (1099511627776) := by simp only [q11EdgeS005G034082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (98870785949 : Int) * 1099511627776 = (98870785949 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G034082F03AtanRatio) = q11EdgeS005G034082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G034082F03AtanH0 : Rat := ((773646227554477826789534797449179564763126995988841499497548299436119065530240137728534623156946695641960402731055423 : Rat) / (315 * 2 ^ 380))
def q11EdgeS005G034082F03AtanH1 : Rat := ((3405712394429870350123719678068786981447684172306036647445736337062734001464342937062929427793 : Rat) / (315 * 2 ^ 304))
def q11EdgeS005G034082F03AtanH2 : Rat := ((27019647265671769502305415499257468900557318512743888256457521235893023 : Rat) / (315 * 2 ^ 228))
def q11EdgeS005G034082F03AtanH3 : Rat := ((51059912582880562195279117374124507651309649789 : Rat) / (63 * 2 ^ 152))
def q11EdgeS005G034082F03AtanH4 : Rat := ((75057983664404226212725 : Rat) / (9 * 2 ^ 76))
def q11EdgeS005G034082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G034082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G034082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G034082F03AtanP1 : Rat := ((610964519623452141169 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G034082F03AtanP2 : Rat := ((373277644238715636486368937750210704686561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G034082F03AtanP3 : Rat := ((228059396598480766574820748643045799459936724646899798469129809 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G034082F03AtanP4 : Rat := ((139336199688405156804169625499454861545885155699357515027255284937620438769254006721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G034082F03AtanP5 : Rat := ((85129474308783858542066618070025316491301315054146614439799683433494617164756883355627201814039766796849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G034082F03AtanP6 : Rat := ((52011088376863140643520445447586769501926505580662836480343827989842713353215429674913498273027690223812193575839941692376481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G034082F03AtanH6_exact : hsum (-q11EdgeS005G034082F03AtanDown ^ 2) 6 0 = q11EdgeS005G034082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G034082F03AtanDown = N3.frac (24717696487) (274877906944) := by simp only [q11EdgeS005G034082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24717696487 : Int) * (24717696487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (610964519623452141169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F03AtanDown ^ 2) = (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) := pow_two q11EdgeS005G034082F03AtanDown
  have hBridge8 : (q11EdgeS005G034082F03AtanDown ^ 2) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F03AtanDown ^ 2)) = N3.frac (-610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G034082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G034082F03AtanH5_exact : hsum (-q11EdgeS005G034082F03AtanDown ^ 2) 5 1 = q11EdgeS005G034082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G034082F03AtanDown = N3.frac (24717696487) (274877906944) := by simp only [q11EdgeS005G034082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24717696487 : Int) * (24717696487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (610964519623452141169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F03AtanDown ^ 2) = (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) := pow_two q11EdgeS005G034082F03AtanDown
  have hBridge8 : (q11EdgeS005G034082F03AtanDown ^ 2) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F03AtanDown ^ 2)) = N3.frac (-610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G034082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-610964519623452141169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH6)) = q11EdgeS005G034082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F03AtanDown ^ 2) 5 0 q11EdgeS005G034082F03AtanH6 q11EdgeS005G034082F03AtanH5 q11EdgeS005G034082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8298f4349e50a5fb : q11EdgeS005G034082F03AtanH4 = N3.frac (75057983664404226212725) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F03AtanH4_exact : hsum (-q11EdgeS005G034082F03AtanDown ^ 2) 4 2 = q11EdgeS005G034082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G034082F03AtanDown = N3.frac (24717696487) (274877906944) := by simp only [q11EdgeS005G034082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24717696487 : Int) * (24717696487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (610964519623452141169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F03AtanDown ^ 2) = (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) := pow_two q11EdgeS005G034082F03AtanDown
  have hBridge8 : (q11EdgeS005G034082F03AtanDown ^ 2) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F03AtanDown ^ 2)) = N3.frac (-610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F03AtanH4 = N3.frac (75057983664404226212725) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8298f4349e50a5fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G034082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-610964519623452141169 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-55542229056677467379 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH5) = N3.frac (-55542229056677467379) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-55542229056677467379 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75057983664404226212725 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH5)) = N3.frac (75057983664404226212725) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75057983664404226212725 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75057983664404226212725 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH5)) = q11EdgeS005G034082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F03AtanDown ^ 2) 4 1 q11EdgeS005G034082F03AtanH5 q11EdgeS005G034082F03AtanH4 q11EdgeS005G034082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6d865a6c44bc6629 : q11EdgeS005G034082F03AtanH3 = N3.frac (51059912582880562195279117374124507651309649789) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F03AtanH3_exact : hsum (-q11EdgeS005G034082F03AtanDown ^ 2) 3 3 = q11EdgeS005G034082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G034082F03AtanDown = N3.frac (24717696487) (274877906944) := by simp only [q11EdgeS005G034082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24717696487 : Int) * (24717696487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (610964519623452141169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F03AtanDown ^ 2) = (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) := pow_two q11EdgeS005G034082F03AtanDown
  have hBridge8 : (q11EdgeS005G034082F03AtanDown ^ 2) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F03AtanDown ^ 2)) = N3.frac (-610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F03AtanH3 = N3.frac (51059912582880562195279117374124507651309649789) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6d865a6c44bc6629
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F03AtanH4 = N3.frac (75057983664404226212725) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8298f4349e50a5fb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-610964519623452141169 : Int) * (75057983664404226212725 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-45857764933427646117025360865331036924175525 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH4) = N3.frac (-45857764933427646117025360865331036924175525) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-45857764933427646117025360865331036924175525 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51059912582880562195279117374124507651309649789 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH4)) = N3.frac (51059912582880562195279117374124507651309649789) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51059912582880562195279117374124507651309649789 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51059912582880562195279117374124507651309649789 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH4)) = q11EdgeS005G034082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F03AtanDown ^ 2) 3 2 q11EdgeS005G034082F03AtanH4 q11EdgeS005G034082F03AtanH3 q11EdgeS005G034082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_451ad25c17458257 : q11EdgeS005G034082F03AtanH2 = N3.frac (27019647265671769502305415499257468900557318512743888256457521235893023) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F03AtanH2_exact : hsum (-q11EdgeS005G034082F03AtanDown ^ 2) 2 4 = q11EdgeS005G034082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G034082F03AtanDown = N3.frac (24717696487) (274877906944) := by simp only [q11EdgeS005G034082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24717696487 : Int) * (24717696487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (610964519623452141169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F03AtanDown ^ 2) = (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) := pow_two q11EdgeS005G034082F03AtanDown
  have hBridge8 : (q11EdgeS005G034082F03AtanDown ^ 2) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F03AtanDown ^ 2)) = N3.frac (-610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F03AtanH2 = N3.frac (27019647265671769502305415499257468900557318512743888256457521235893023) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_451ad25c17458257
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F03AtanH3 = N3.frac (51059912582880562195279117374124507651309649789) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6d865a6c44bc6629
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-610964519623452141169 : Int) * (51059912582880562195279117374124507651309649789 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-31195794963215082143787141691663763693784613035401760898983579063341 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH3) = N3.frac (-31195794963215082143787141691663763693784613035401760898983579063341) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-31195794963215082143787141691663763693784613035401760898983579063341 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27019647265671769502305415499257468900557318512743888256457521235893023 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH3)) = N3.frac (27019647265671769502305415499257468900557318512743888256457521235893023) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27019647265671769502305415499257468900557318512743888256457521235893023 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27019647265671769502305415499257468900557318512743888256457521235893023 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH3)) = q11EdgeS005G034082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F03AtanDown ^ 2) 2 3 q11EdgeS005G034082F03AtanH3 q11EdgeS005G034082F03AtanH2 q11EdgeS005G034082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1fc61523f2347a04 : q11EdgeS005G034082F03AtanH1 = N3.frac (3405712394429870350123719678068786981447684172306036647445736337062734001464342937062929427793) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F03AtanH1_exact : hsum (-q11EdgeS005G034082F03AtanDown ^ 2) 1 5 = q11EdgeS005G034082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G034082F03AtanDown = N3.frac (24717696487) (274877906944) := by simp only [q11EdgeS005G034082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24717696487 : Int) * (24717696487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (610964519623452141169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F03AtanDown ^ 2) = (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) := pow_two q11EdgeS005G034082F03AtanDown
  have hBridge8 : (q11EdgeS005G034082F03AtanDown ^ 2) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F03AtanDown ^ 2)) = N3.frac (-610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F03AtanH1 = N3.frac (3405712394429870350123719678068786981447684172306036647445736337062734001464342937062929427793) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1fc61523f2347a04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F03AtanH2 = N3.frac (27019647265671769502305415499257468900557318512743888256457521235893023) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_451ad25c17458257
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-610964519623452141169 : Int) * (27019647265671769502305415499257468900557318512743888256457521235893023 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-16508045812066274807269078458968329118782729052736253622979617852626582138062729325178163887 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH2) = N3.frac (-16508045812066274807269078458968329118782729052736253622979617852626582138062729325178163887) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-16508045812066274807269078458968329118782729052736253622979617852626582138062729325178163887 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3405712394429870350123719678068786981447684172306036647445736337062734001464342937062929427793 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH2)) = N3.frac (3405712394429870350123719678068786981447684172306036647445736337062734001464342937062929427793) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3405712394429870350123719678068786981447684172306036647445736337062734001464342937062929427793 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3405712394429870350123719678068786981447684172306036647445736337062734001464342937062929427793 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH2)) = q11EdgeS005G034082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F03AtanDown ^ 2) 1 4 q11EdgeS005G034082F03AtanH2 q11EdgeS005G034082F03AtanH1 q11EdgeS005G034082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b0bc941d08fcbce7 : q11EdgeS005G034082F03AtanH0 = N3.frac (773646227554477826789534797449179564763126995988841499497548299436119065530240137728534623156946695641960402731055423) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F03AtanH0_exact : hsum (-q11EdgeS005G034082F03AtanDown ^ 2) 0 6 = q11EdgeS005G034082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G034082F03AtanDown = N3.frac (24717696487) (274877906944) := by simp only [q11EdgeS005G034082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24717696487 : Int) * (24717696487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (610964519623452141169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G034082F03AtanDown ^ 2) = (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) := pow_two q11EdgeS005G034082F03AtanDown
  have hBridge8 : (q11EdgeS005G034082F03AtanDown ^ 2) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G034082F03AtanDown ^ 2)) = N3.frac (-610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G034082F03AtanH0 = N3.frac (773646227554477826789534797449179564763126995988841499497548299436119065530240137728534623156946695641960402731055423) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b0bc941d08fcbce7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G034082F03AtanH1 = N3.frac (3405712394429870350123719678068786981447684172306036647445736337062734001464342937062929427793) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1fc61523f2347a04
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-610964519623452141169 : Int) * (3405712394429870350123719678068786981447684172306036647445736337062734001464342937062929427793 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-2080769437038482702208804522397832024380370898446981777683726959968581846111196183683743736100081036420085828110017 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH1) = N3.frac (-2080769437038482702208804522397832024380370898446981777683726959968581846111196183683743736100081036420085828110017) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-2080769437038482702208804522397832024380370898446981777683726959968581846111196183683743736100081036420085828110017 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (773646227554477826789534797449179564763126995988841499497548299436119065530240137728534623156946695641960402731055423 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH1)) = N3.frac (773646227554477826789534797449179564763126995988841499497548299436119065530240137728534623156946695641960402731055423) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (773646227554477826789534797449179564763126995988841499497548299436119065530240137728534623156946695641960402731055423 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (773646227554477826789534797449179564763126995988841499497548299436119065530240137728534623156946695641960402731055423 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G034082F03AtanDown ^ 2)) * q11EdgeS005G034082F03AtanH1)) = q11EdgeS005G034082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G034082F03AtanDown ^ 2) 0 5 q11EdgeS005G034082F03AtanH1 q11EdgeS005G034082F03AtanH0 q11EdgeS005G034082F03AtanH1_exact hBridge33
theorem q11EdgeS005G034082F03AtanP0_exact : (q11EdgeS005G034082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G034082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G034082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G034082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ca55002f86372cfd : q11EdgeS005G034082F03AtanP1 = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F03AtanP1_exact : (q11EdgeS005G034082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G034082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G034082F03AtanP1 = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ca55002f86372cfd
  have hBridge2 : q11EdgeS005G034082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G034082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G034082F03AtanDown = N3.frac (24717696487) (274877906944) := by simp only [q11EdgeS005G034082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24717696487 : Int) * (24717696487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (610964519623452141169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F03AtanDown ^ 2) = (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) := pow_two q11EdgeS005G034082F03AtanDown
  have hBridge10 : (q11EdgeS005G034082F03AtanDown ^ 2) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (610964519623452141169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (610964519623452141169 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F03AtanP0 * (q11EdgeS005G034082F03AtanDown ^ 2)) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (610964519623452141169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (610964519623452141169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F03AtanP0 * (q11EdgeS005G034082F03AtanDown ^ 2)) = q11EdgeS005G034082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F03AtanDown ^ 2) 0 q11EdgeS005G034082F03AtanP0 q11EdgeS005G034082F03AtanP1 q11EdgeS005G034082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_16f300adaba14e4d : q11EdgeS005G034082F03AtanP2 = N3.frac (373277644238715636486368937750210704686561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F03AtanP2_exact : (q11EdgeS005G034082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G034082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G034082F03AtanP2 = N3.frac (373277644238715636486368937750210704686561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_16f300adaba14e4d
  have hBridge2 : q11EdgeS005G034082F03AtanP1 = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ca55002f86372cfd
  have hBridge3 : q11EdgeS005G034082F03AtanDown = N3.frac (24717696487) (274877906944) := by simp only [q11EdgeS005G034082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24717696487 : Int) * (24717696487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (610964519623452141169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F03AtanDown ^ 2) = (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) := pow_two q11EdgeS005G034082F03AtanDown
  have hBridge10 : (q11EdgeS005G034082F03AtanDown ^ 2) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (610964519623452141169 : Int) * (610964519623452141169 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (373277644238715636486368937750210704686561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F03AtanP1 * (q11EdgeS005G034082F03AtanDown ^ 2)) = N3.frac (373277644238715636486368937750210704686561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (373277644238715636486368937750210704686561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (373277644238715636486368937750210704686561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F03AtanP1 * (q11EdgeS005G034082F03AtanDown ^ 2)) = q11EdgeS005G034082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F03AtanDown ^ 2) 1 q11EdgeS005G034082F03AtanP1 q11EdgeS005G034082F03AtanP2 q11EdgeS005G034082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aa05a933f9b7d03e : q11EdgeS005G034082F03AtanP3 = N3.frac (228059396598480766574820748643045799459936724646899798469129809) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F03AtanP3_exact : (q11EdgeS005G034082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G034082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G034082F03AtanP3 = N3.frac (228059396598480766574820748643045799459936724646899798469129809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_aa05a933f9b7d03e
  have hBridge2 : q11EdgeS005G034082F03AtanP2 = N3.frac (373277644238715636486368937750210704686561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_16f300adaba14e4d
  have hBridge3 : q11EdgeS005G034082F03AtanDown = N3.frac (24717696487) (274877906944) := by simp only [q11EdgeS005G034082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24717696487 : Int) * (24717696487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (610964519623452141169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F03AtanDown ^ 2) = (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) := pow_two q11EdgeS005G034082F03AtanDown
  have hBridge10 : (q11EdgeS005G034082F03AtanDown ^ 2) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (373277644238715636486368937750210704686561 : Int) * (610964519623452141169 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (228059396598480766574820748643045799459936724646899798469129809 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F03AtanP2 * (q11EdgeS005G034082F03AtanDown ^ 2)) = N3.frac (228059396598480766574820748643045799459936724646899798469129809) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (228059396598480766574820748643045799459936724646899798469129809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (228059396598480766574820748643045799459936724646899798469129809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F03AtanP2 * (q11EdgeS005G034082F03AtanDown ^ 2)) = q11EdgeS005G034082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F03AtanDown ^ 2) 2 q11EdgeS005G034082F03AtanP2 q11EdgeS005G034082F03AtanP3 q11EdgeS005G034082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5ed1f2acfa378c95 : q11EdgeS005G034082F03AtanP4 = N3.frac (139336199688405156804169625499454861545885155699357515027255284937620438769254006721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F03AtanP4_exact : (q11EdgeS005G034082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G034082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G034082F03AtanP4 = N3.frac (139336199688405156804169625499454861545885155699357515027255284937620438769254006721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5ed1f2acfa378c95
  have hBridge2 : q11EdgeS005G034082F03AtanP3 = N3.frac (228059396598480766574820748643045799459936724646899798469129809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_aa05a933f9b7d03e
  have hBridge3 : q11EdgeS005G034082F03AtanDown = N3.frac (24717696487) (274877906944) := by simp only [q11EdgeS005G034082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24717696487 : Int) * (24717696487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (610964519623452141169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F03AtanDown ^ 2) = (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) := pow_two q11EdgeS005G034082F03AtanDown
  have hBridge10 : (q11EdgeS005G034082F03AtanDown ^ 2) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (228059396598480766574820748643045799459936724646899798469129809 : Int) * (610964519623452141169 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (139336199688405156804169625499454861545885155699357515027255284937620438769254006721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F03AtanP3 * (q11EdgeS005G034082F03AtanDown ^ 2)) = N3.frac (139336199688405156804169625499454861545885155699357515027255284937620438769254006721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139336199688405156804169625499454861545885155699357515027255284937620438769254006721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (139336199688405156804169625499454861545885155699357515027255284937620438769254006721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F03AtanP3 * (q11EdgeS005G034082F03AtanDown ^ 2)) = q11EdgeS005G034082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F03AtanDown ^ 2) 3 q11EdgeS005G034082F03AtanP3 q11EdgeS005G034082F03AtanP4 q11EdgeS005G034082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d046c4f58d8472cc : q11EdgeS005G034082F03AtanP5 = N3.frac (85129474308783858542066618070025316491301315054146614439799683433494617164756883355627201814039766796849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F03AtanP5_exact : (q11EdgeS005G034082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G034082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G034082F03AtanP5 = N3.frac (85129474308783858542066618070025316491301315054146614439799683433494617164756883355627201814039766796849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d046c4f58d8472cc
  have hBridge2 : q11EdgeS005G034082F03AtanP4 = N3.frac (139336199688405156804169625499454861545885155699357515027255284937620438769254006721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5ed1f2acfa378c95
  have hBridge3 : q11EdgeS005G034082F03AtanDown = N3.frac (24717696487) (274877906944) := by simp only [q11EdgeS005G034082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24717696487 : Int) * (24717696487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (610964519623452141169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F03AtanDown ^ 2) = (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) := pow_two q11EdgeS005G034082F03AtanDown
  have hBridge10 : (q11EdgeS005G034082F03AtanDown ^ 2) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139336199688405156804169625499454861545885155699357515027255284937620438769254006721 : Int) * (610964519623452141169 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (85129474308783858542066618070025316491301315054146614439799683433494617164756883355627201814039766796849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F03AtanP4 * (q11EdgeS005G034082F03AtanDown ^ 2)) = N3.frac (85129474308783858542066618070025316491301315054146614439799683433494617164756883355627201814039766796849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85129474308783858542066618070025316491301315054146614439799683433494617164756883355627201814039766796849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (85129474308783858542066618070025316491301315054146614439799683433494617164756883355627201814039766796849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F03AtanP4 * (q11EdgeS005G034082F03AtanDown ^ 2)) = q11EdgeS005G034082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F03AtanDown ^ 2) 4 q11EdgeS005G034082F03AtanP4 q11EdgeS005G034082F03AtanP5 q11EdgeS005G034082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c36ccf2f12c3c176 : q11EdgeS005G034082F03AtanP6 = N3.frac (52011088376863140643520445447586769501926505580662836480343827989842713353215429674913498273027690223812193575839941692376481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F03AtanP6_exact : (q11EdgeS005G034082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G034082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G034082F03AtanP6 = N3.frac (52011088376863140643520445447586769501926505580662836480343827989842713353215429674913498273027690223812193575839941692376481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c36ccf2f12c3c176
  have hBridge2 : q11EdgeS005G034082F03AtanP5 = N3.frac (85129474308783858542066618070025316491301315054146614439799683433494617164756883355627201814039766796849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d046c4f58d8472cc
  have hBridge3 : q11EdgeS005G034082F03AtanDown = N3.frac (24717696487) (274877906944) := by simp only [q11EdgeS005G034082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24717696487 : Int) * (24717696487 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (610964519623452141169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G034082F03AtanDown ^ 2) = (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanDown) := pow_two q11EdgeS005G034082F03AtanDown
  have hBridge10 : (q11EdgeS005G034082F03AtanDown ^ 2) = N3.frac (610964519623452141169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85129474308783858542066618070025316491301315054146614439799683433494617164756883355627201814039766796849 : Int) * (610964519623452141169 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (52011088376863140643520445447586769501926505580662836480343827989842713353215429674913498273027690223812193575839941692376481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G034082F03AtanP5 * (q11EdgeS005G034082F03AtanDown ^ 2)) = N3.frac (52011088376863140643520445447586769501926505580662836480343827989842713353215429674913498273027690223812193575839941692376481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52011088376863140643520445447586769501926505580662836480343827989842713353215429674913498273027690223812193575839941692376481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (52011088376863140643520445447586769501926505580662836480343827989842713353215429674913498273027690223812193575839941692376481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G034082F03AtanP5 * (q11EdgeS005G034082F03AtanDown ^ 2)) = q11EdgeS005G034082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G034082F03AtanDown ^ 2) 5 q11EdgeS005G034082F03AtanP5 q11EdgeS005G034082F03AtanP6 q11EdgeS005G034082F03AtanP5_exact hBridge19
def q11EdgeS005G034082F03AtanSeries : QI := ⟨((18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963 : Rat) / (4095 * 2 ^ 494)), ((18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS005G034082F03AtanShifted : QI := ⟨((18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963 : Rat) / (4095 * 2 ^ 494)), ((18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS005G034082F03AtanPositive : QI := ⟨((5916851212817352788128067382553353569276201639667141848519199555388763415551648721724684097145097017531102575415083689390486235588997188692909745285545699418535264983 : Rat) / (78105926513671875 * 2 ^ 494)), ((5916851212821001542597316923870498644105287527957610274885554050404788951309680194899945320449506133704635697487436199542085010816261482116449082120579224475006762281 : Rat) / (78105926513671875 * 2 ^ 494))⟩
def q11EdgeS005G034082F03AtanValue : QI := ⟨((1628503246043 : Rat) / 1099511627776), ((1628503246045 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3fbc8699119beca7 : q11EdgeS005G034082F03AtanSeries.lo = N3.frac (18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8458acf8561ad87d : q11EdgeS005G034082F03AtanSeries.hi = N3.frac (18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F03AtanSeries_exact : atser q11EdgeS005G034082F03AtanRatio = q11EdgeS005G034082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G034082F03AtanRatio q11EdgeS005G034082F03AtanDown q11EdgeS005G034082F03AtanUp q11EdgeS005G034082F03AtanH0 q11EdgeS005G034082F03AtanP6 q11EdgeS005G034082F03AtanSeries
    q11EdgeS005G034082F03AtanDown_exact q11EdgeS005G034082F03AtanUp_exact q11EdgeS005G034082F03AtanH0_exact q11EdgeS005G034082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F03AtanDown = N3.frac (24717696487) (274877906944) := by simp only [q11EdgeS005G034082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082F03AtanUp = N3.frac (98870785949) (1099511627776) := by simp only [q11EdgeS005G034082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G034082F03AtanH0 = N3.frac (773646227554477826789534797449179564763126995988841499497548299436119065530240137728534623156946695641960402731055423) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b0bc941d08fcbce7
  have hBridge7 : q11EdgeS005G034082F03AtanP6 = N3.frac (52011088376863140643520445447586769501926505580662836480343827989842713353215429674913498273027690223812193575839941692376481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c36ccf2f12c3c176
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (24717696487 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G034082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (24717696487 : Int) * (773646227554477826789534797449179564763126995988841499497548299436119065530240137728534623156946695641960402731055423 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (19122752641004119180355078751273842288977733135888250623330361866084984306970539444598996414464330188515542856378513834889399001 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanH0) = N3.frac (19122752641004119180355078751273842288977733135888250623330361866084984306970539444598996414464330188515542856378513834889399001) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24717696487 : Int) * (52011088376863140643520445447586769501926505580662836480343827989842713353215429674913498273027690223812193575839941692376481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1285594296457836583564132233752490635145447526723335688401650081656667507533321016229804928292097105498846900897302894843938979095122247 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanP6) = N3.frac (1285594296457836583564132233752490635145447526723335688401650081656667507533321016229804928292097105498846900897302894843938979095122247) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1285594296457836583564132233752490635145447526723335688401650081656667507533321016229804928292097105498846900897302894843938979095122247 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1285594296457836583564132233752490635145447526723335688401650081656667507533321016229804928292097105498846900897302894843938979095122247 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanP6) / (13 : Rat)) = N3.frac (1285594296457836583564132233752490635145447526723335688401650081656667507533321016229804928292097105498846900897302894843938979095122247) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((19122752641004119180355078751273842288977733135888250623330361866084984306970539444598996414464330188515542856378513834889399001 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1285594296457836583564132233752490635145447526723335688401650081656667507533321016229804928292097105498846900897302894843938979095122247 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanH0) - ((q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanP6) / (13 : Rat))) = N3.frac (18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((19122752641004119180355078751273842288977733135888250623330361866084984306970539444598996414464330188515542856378513834889399001 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1285594296457836583564132233752490635145447526723335688401650081656667507533321016229804928292097105498846900897302894843938979095122247 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (18783366395474052004225637987345070412217307352843544276362747900703794081993515119275275746045391033948198326284999805984988185782685254822342978388573 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanH0) + ((q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanP6) / (13 : Rat))) = N3.frac (18783366395474052004225637987345070412217307352843544276362747900703794081993515119275275746045391033948198326284999805984988185782685254822342978388573) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((98870785949 : Int) * 274877906944 - (24717696487 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G034082F03AtanUp - q11EdgeS005G034082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((18783366395474052004225637987345070412217307352843544276362747900703794081993515119275275746045391033948198326284999805984988185782685254822342978388573 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanH0) + ((q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G034082F03AtanUp - q11EdgeS005G034082F03AtanDown)) = N3.frac (18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G034082F03AtanSeries.lo = N3.frac (18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3fbc8699119beca7
  have hBridge52 : q11EdgeS005G034082F03AtanSeries.hi = N3.frac (18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8458acf8561ad87d
  have hInt53 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanH0) - ((q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanP6) / (13 : Rat))) = q11EdgeS005G034082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanH0) + ((q11EdgeS005G034082F03AtanDown * q11EdgeS005G034082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G034082F03AtanUp - q11EdgeS005G034082F03AtanDown)) = q11EdgeS005G034082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_36c0c3faf09166e8 : q11EdgeS005G034082F03AtanShifted.lo = N3.frac (18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81fe2b5beb9f3393 : q11EdgeS005G034082F03AtanShifted.hi = N3.frac (18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F03AtanShifted_exact : atanS q11EdgeS005G034082F03AtanReduced = q11EdgeS005G034082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G034082F03AtanReduced q11EdgeS005G034082F03AtanRatio q11EdgeS005G034082F03AtanIndex q11EdgeS005G034082F03AtanSeries q11EdgeS005G034082F03AtanShifted
    q11EdgeS005G034082F03AtanIndex_exact q11EdgeS005G034082F03AtanRatio_exact q11EdgeS005G034082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F03AtanSeries.lo = N3.frac (18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3fbc8699119beca7
  have hBridge5 : q11EdgeS005G034082F03AtanSeries.hi = N3.frac (18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8458acf8561ad87d
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963 : Int) * 1) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963 : Int) * 1 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G034082F03AtanSeries.lo) = N3.frac (18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053 : Int) * 1) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053 : Int) * 1 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G034082F03AtanSeries.hi) = N3.frac (18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G034082F03AtanShifted.lo = N3.frac (18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36c0c3faf09166e8
  have hBridge17 : q11EdgeS005G034082F03AtanShifted.hi = N3.frac (18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_81fe2b5beb9f3393
  have hInt18 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G034082F03AtanSeries.lo) = q11EdgeS005G034082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G034082F03AtanSeries.hi) = q11EdgeS005G034082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G034082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c205c131753d68c6 : q11EdgeS005G034082F03AtanPositive.lo = N3.frac (5916851212817352788128067382553353569276201639667141848519199555388763415551648721724684097145097017531102575415083689390486235588997188692909745285545699418535264983) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d6d4ed54dc3816f : q11EdgeS005G034082F03AtanPositive.hi = N3.frac (5916851212821001542597316923870498644105287527957610274885554050404788951309680194899945320449506133704635697487436199542085010816261482116449082120579224475006762281) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G034082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G034082F03AtanPositive_exact : atanP q11EdgeS005G034082F03AtanMagnitude = q11EdgeS005G034082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G034082F03AtanMagnitude q11EdgeS005G034082F03AtanReduced q11EdgeS005G034082F03AtanShifted q11EdgeS005G034082F03AtanPositive
    q11EdgeS005G034082F03AtanReduced_exact q11EdgeS005G034082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F03AtanMagnitude = N3.frac (937530704319927636211869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 84305063489450000000000 < (937530704319927636211869 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G034082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G034082F03AtanShifted.lo = N3.frac (18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36c0c3faf09166e8
  have hBridge24 : q11EdgeS005G034082F03AtanShifted.hi = N3.frac (18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_81fe2b5beb9f3393
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) - (18783366395664541897089030641220237195788595581206946604171680217942367033394777063904035073790719184519261481547164447647558425695506003217170307433053 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (5916851212817352788128067382553353569276201639667141848519199555388763415551648721724684097145097017531102575415083689390486235588997188692909745285545699418535264983 : Int) * 100000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082F03AtanShifted.hi) = N3.frac (5916851212817352788128067382553353569276201639667141848519199555388763415551648721724684097145097017531102575415083689390486235588997188692909745285545699418535264983) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) - (18783366395473242079818869550297425008910043283743402644420912199220101042442071418745529753805166256843374305108535532437422884958933573265513051372963 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) = (5916851212821001542597316923870498644105287527957610274885554050404788951309680194899945320449506133704635697487436199542085010816261482116449082120579224475006762281 : Int) * 200000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082F03AtanShifted.lo) = N3.frac (5916851212821001542597316923870498644105287527957610274885554050404788951309680194899945320449506133704635697487436199542085010816261482116449082120579224475006762281) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G034082F03AtanPositive.lo = N3.frac (5916851212817352788128067382553353569276201639667141848519199555388763415551648721724684097145097017531102575415083689390486235588997188692909745285545699418535264983) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c205c131753d68c6
  have hBridge46 : q11EdgeS005G034082F03AtanPositive.hi = N3.frac (5916851212821001542597316923870498644105287527957610274885554050404788951309680194899945320449506133704635697487436199542085010816261482116449082120579224475006762281) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d6d4ed54dc3816f
  have hInt47 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (5916851212817352788128067382553353569276201639667141848519199555388763415551648721724684097145097017531102575415083689390486235588997188692909745285545699418535264983 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (5916851212817352788128067382553353569276201639667141848519199555388763415551648721724684097145097017531102575415083689390486235588997188692909745285545699418535264983 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G034082F03AtanShifted.hi) = q11EdgeS005G034082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (5916851212821001542597316923870498644105287527957610274885554050404788951309680194899945320449506133704635697487436199542085010816261482116449082120579224475006762281 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) = (5916851212821001542597316923870498644105287527957610274885554050404788951309680194899945320449506133704635697487436199542085010816261482116449082120579224475006762281 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G034082F03AtanShifted.lo) = q11EdgeS005G034082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G034082F03AtanValue_exact : atanI q11EdgeS005G034082F03AtanArgument = q11EdgeS005G034082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G034082F03AtanArgument q11EdgeS005G034082F03AtanMagnitude q11EdgeS005G034082F03AtanPositive q11EdgeS005G034082F03AtanValue
    q11EdgeS005G034082F03AtanMagnitude_exact q11EdgeS005G034082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F03AtanArgument = N3.frac (937530704319927636211869) (84305063489450000000000) := by simp only [q11EdgeS005G034082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (84305063489450000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 84305063489450000000000 ≤ (937530704319927636211869 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G034082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G034082F03AtanPositive.lo = N3.frac (5916851212817352788128067382553353569276201639667141848519199555388763415551648721724684097145097017531102575415083689390486235588997188692909745285545699418535264983) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c205c131753d68c6
  have hBridge10 : q11EdgeS005G034082F03AtanPositive.hi = N3.frac (5916851212821001542597316923870498644105287527957610274885554050404788951309680194899945320449506133704635697487436199542085010816261482116449082120579224475006762281) (((78105926513671875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2d6d4ed54dc3816f
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1628503246043 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) ≤ (5916851212817352788128067382553353569276201639667141848519199555388763415551648721724684097145097017531102575415083689390486235588997188692909745285545699418535264983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2939977608868118817590259281565177932194775764388014845904806253705281068916265906573672924931268977136243662872823046005664873069788216881124279310125907117822967808 rfl
  have hInt13 : (5916851212817352788128067382553353569276201639667141848519199555388763415551648721724684097145097017531102575415083689390486235588997188692909745285545699418535264983 : Int) * 1099511627776 < ((1628503246043 : Int)+1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1054884989114377491005878423435764574692883421303565423710271168065311828104652910424031291332793404707347363046601991730853708307301010721768930289874092882177032191 rfl
  have hBridge14 : (rdn q11EdgeS005G034082F03AtanPositive.lo) = N3.frac (1628503246043) 1099511627776 := root129_rdn_cert (1628503246043 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1628503246045 : Int)-1) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) < (5916851212821001542597316923870498644105287527957610274885554050404788951309680194899945320449506133704635697487436199542085010816261482116449082120579224475006762281 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2956962976725140619749669859033785449670953958300062310414444859230367308266094059019861590482098134116275519417331887246453889170927027933498188082384224189788717055 rfl
  have hInt17 : (5916851212821001542597316923870498644105287527957610274885554050404788951309680194899945320449506133704635697487436199542085010816261482116449082120579224475006762281 : Int) * 1099511627776 ≤ (1628503246045 : Int) * ((78105926513671875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1037899621257355688846467845967157057216705227391517959200632562540225588754824757977842625781964247727315506502093150490064692206162199669395021517615775810211282944 rfl
  have hBridge18 : (rup q11EdgeS005G034082F03AtanPositive.hi) = N3.frac (1628503246045) 1099511627776 := root129_rup_cert (1628503246045 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G034082F03AtanValue.lo = N3.frac (1628503246043) (1099511627776) := by simp only [q11EdgeS005G034082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G034082F03AtanValue.hi = N3.frac (1628503246045) (1099511627776) := by simp only [q11EdgeS005G034082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1628503246043 : Int) * 1099511627776 = (1628503246043 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G034082F03AtanPositive.lo) = q11EdgeS005G034082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1628503246045 : Int) * 1099511627776 = (1628503246045 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G034082F03AtanPositive.hi) = q11EdgeS005G034082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G034082F03 : EV := ⟨⟨((1343668572107 : Rat) / 1099511627776), ((335917143103 : Rat) / 274877906944)⟩, ⟨((168590312577 : Rat) / 137438953472), ((2697445001411 : Rat) / 2199023255552)⟩, ⟨((1628503246043 : Rat) / 1099511627776), ((1628503246045 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G034082F03AtU_exact : edge q11EdgeS005G034082F03U q11EdgeS005G034082Y = q11EdgeS005G034082F03 := by
  refine q11Edge082_exact q11EdgeS005G034082F03U q11EdgeS005G034082Y q11EdgeS005G034082F03LogArgument q11EdgeS005G034082F03AtanArgument q11EdgeS005G034082F03LogValue q11EdgeS005G034082F03AtanValue q11EdgeS005G034082F03
    q11EdgeS005G034082F03LogArgument_exact q11EdgeS005G034082F03AtanArgument_exact q11EdgeS005G034082F03LogValue_exact q11EdgeS005G034082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G034082F03U = N3.frac (937530704319927636211869) (276060572069952724405000) := by simp only [q11EdgeS005G034082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (276060572069952724405000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 276060572069952724405000 ≤ (937530704319927636211869 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G034082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (55212114413990544881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 55212114413990544881 ≤ (16861012697890000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G034082F03LogValue.lo = N3.frac (168590312577) (68719476736) := by simp only [q11EdgeS005G034082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G034082F03LogValue.hi = N3.frac (2697445001411) (1099511627776) := by simp only [q11EdgeS005G034082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (168590312577 : Int) * (137438953472 : Int) = (168590312577 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F03LogValue.lo) = N3.frac (168590312577) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2697445001411 : Int) * (2199023255552 : Int) = (2697445001411 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F03LogValue.hi) = N3.frac (2697445001411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G034082F03AtanValue.lo = N3.frac (1628503246043) (1099511627776) := by simp only [q11EdgeS005G034082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G034082F03AtanValue.hi = N3.frac (1628503246045) (1099511627776) := by simp only [q11EdgeS005G034082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((168590312577 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (31151359105 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F03LogValue.lo) - (1 : Rat)) = N3.frac (31151359105) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (7588295224035187043747686776832000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (937530704319927636211869 : Int) * (31151359105 : Int) * (7588295224035187043747686776832000 : Int) = (5841071128446728120649946616443449 : Int) * 276060572069952724405000 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F03LogValue.lo) - (1 : Rat))) = N3.frac (5841071128446728120649946616443449) (7588295224035187043747686776832000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16861012697890000000 : Int) * (1628503246043 : Int) * (474268451502199190234230423552 : Int) = (214517296172547702319916171875 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G034082Y * q11EdgeS005G034082F03AtanValue.lo) = N3.frac (214517296172547702319916171875) (474268451502199190234230423552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7588295224035187043747686776832000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (474268451502199190234230423552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (7588295224035187043747686776832000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((5841071128446728120649946616443449 : Int) * 474268451502199190234230423552 + (214517296172547702319916171875 : Int) * 7588295224035187043747686776832000) * (7588295224035187043747686776832000 : Int) = (9273347867207491357768605366443449 : Int) * 7588295224035187043747686776832000 * 474268451502199190234230423552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F03AtanValue.lo)) = N3.frac (9273347867207491357768605366443449) (7588295224035187043747686776832000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2697445001411 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (498421745859 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F03LogValue.hi) - (1 : Rat)) = N3.frac (498421745859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (937530704319927636211869 : Int) * (498421745859 : Int) * (607063617922814963499814942146560000 : Int) = (467285690443556245725262776197400471 : Int) * 276060572069952724405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F03LogValue.hi) - (1 : Rat))) = N3.frac (467285690443556245725262776197400471) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (36482188577092245402633109504 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (16861012697890000000 : Int) * (1628503246045 : Int) * (36482188577092245402633109504 : Int) = (16501330474831627357178515625 : Int) * 55212114413990544881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G034082Y * q11EdgeS005G034082F03AtanValue.hi) = N3.frac (16501330474831627357178515625) (36482188577092245402633109504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (36482188577092245402633109504 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (607063617922814963499814942146560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((467285690443556245725262776197400471 : Int) * 36482188577092245402633109504 + (16501330474831627357178515625 : Int) * 607063617922814963499814942146560000) * (607063617922814963499814942146560000 : Int) = (741867829544754524948713276197400471 : Int) * 607063617922814963499814942146560000 * 36482188577092245402633109504 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F03AtanValue.hi)) = N3.frac (741867829544754524948713276197400471) (607063617922814963499814942146560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7588295224035187043747686776832000 : Nat) := by decide +kernel
  have hInt79 : (1343668572107 : Int) * 7588295224035187043747686776832000 ≤ (9273347867207491357768605366443449 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (9273347867207491357768605366443449 : Int) * 1099511627776 < ((1343668572107 : Int)+1) * 7588295224035187043747686776832000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F03AtanValue.lo))) = N3.frac (1343668572107) 1099511627776 := root129_rdn_cert (1343668572107 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (607063617922814963499814942146560000 : Nat) := by decide +kernel
  have hInt83 : ((1343668572412 : Int)-1) * 607063617922814963499814942146560000 < (741867829544754524948713276197400471 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (741867829544754524948713276197400471 : Int) * 1099511627776 ≤ (1343668572412 : Int) * 607063617922814963499814942146560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F03AtanValue.hi))) = N3.frac (1343668572412) 1099511627776 := root129_rup_cert (1343668572412 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G034082F03.g.lo = N3.frac (1343668572107) (1099511627776) := by simp only [q11EdgeS005G034082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1343668572107 : Int) * 1099511627776 = (1343668572107 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F03AtanValue.lo))) = q11EdgeS005G034082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G034082F03.g.hi = N3.frac (335917143103) (274877906944) := by simp only [q11EdgeS005G034082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1343668572412 : Int) * 274877906944 = (335917143103 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G034082Y * q11EdgeS005G034082F03AtanValue.hi))) = q11EdgeS005G034082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G034082F03.l.lo = N3.frac (168590312577) (137438953472) := by simp only [q11EdgeS005G034082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (168590312577 : Int) * 137438953472 = (168590312577 : Int) * 137438953472 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F03LogValue.lo) = q11EdgeS005G034082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G034082F03.l.hi = N3.frac (2697445001411) (2199023255552) := by simp only [q11EdgeS005G034082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2697445001411 : Int) * 2199023255552 = (2697445001411 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G034082F03LogValue.hi) = q11EdgeS005G034082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G034082F03.a.lo = N3.frac (1628503246043) (1099511627776) := by simp only [q11EdgeS005G034082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1628503246043 : Int) * 1099511627776 = (1628503246043 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G034082F03AtanValue.lo = q11EdgeS005G034082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G034082F03.a.hi = N3.frac (1628503246045) (1099511627776) := by simp only [q11EdgeS005G034082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1628503246045 : Int) * 1099511627776 = (1628503246045 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G034082F03AtanValue.hi = q11EdgeS005G034082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G034082F03_exact : edge (q11EdgeS005G034082X + frequencyEdge 3) q11EdgeS005G034082Y = q11EdgeS005G034082F03 := by
  rw [q11EdgeS005G034082F03U_exact]
  exact q11EdgeS005G034082F03AtU_exact

end Li2Lean.P0.Q11Data
end
