/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G024.Coordinates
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

def q11EdgeS005G024082P01U : Rat := ((-3131518026852705283753 : Rat) / 18132174460877199702500)
def q11EdgeS005G024082P01LogArgument : Rat := ((214748120378218768010303660164096284245765009 : Rat) / 328775750679687367684749675618066088506250000)
def q11EdgeS005G024082P01AtanArgument : Rat := ((-3131518026852705283753 : Rat) / 14315785525975000000000)
theorem q11EdgeS005G024082P01U_exact : q11EdgeS005G024082X - pinnedEdge 1 = q11EdgeS005G024082P01U := by
  have hBridge1 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (18132174460877199702500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7336094791952489209369 : Int) * 32 - (12 : Int) * 36264348921754399405000) * (18132174460877199702500 : Int) = (-3131518026852705283753 : Int) * 36264348921754399405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082X - pinnedEdge 1) = N3.frac (-3131518026852705283753) (18132174460877199702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G024082P01U = N3.frac (-3131518026852705283753) (18132174460877199702500) := by simp only [q11EdgeS005G024082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (18132174460877199702500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (18132174460877199702500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3131518026852705283753 : Int) * 18132174460877199702500 = (-3131518026852705283753 : Int) * 18132174460877199702500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G024082X - pinnedEdge 1) = q11EdgeS005G024082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G024082P01LogArgument_exact : q11EdgeS005G024082P01U ^ 2 + q11EdgeS005G024082Y ^ 2 = q11EdgeS005G024082P01LogArgument := by
  have hBridge1 : q11EdgeS005G024082P01U = N3.frac (-3131518026852705283753) (18132174460877199702500) := by simp only [q11EdgeS005G024082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (18132174460877199702500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (18132174460877199702500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (328775750679687367684749675618066088506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3131518026852705283753 : Int) * (-3131518026852705283753 : Int) * (328775750679687367684749675618066088506250000 : Int) = (9806405152503460610603035164096284245765009 : Int) * 18132174460877199702500 * 18132174460877199702500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P01U * q11EdgeS005G024082P01U) = N3.frac (9806405152503460610603035164096284245765009) (328775750679687367684749675618066088506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P01U ^ 2) = (q11EdgeS005G024082P01U * q11EdgeS005G024082P01U) := pow_two q11EdgeS005G024082P01U
  have hBridge8 : (q11EdgeS005G024082P01U ^ 2) = N3.frac (9806405152503460610603035164096284245765009) (328775750679687367684749675618066088506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52604120108749978829559948098890574161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5726314210390000000 : Int) * (5726314210390000000 : Int) * (52604120108749978829559948098890574161 : Int) = (32790674436114449183952100000000000000 : Int) * 7252869784350879881 * 7252869784350879881 := by decide +kernel
  have hBridge14 : (q11EdgeS005G024082Y * q11EdgeS005G024082Y) = N3.frac (32790674436114449183952100000000000000) (52604120108749978829559948098890574161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G024082Y ^ 2) = (q11EdgeS005G024082Y * q11EdgeS005G024082Y) := pow_two q11EdgeS005G024082Y
  have hBridge16 : (q11EdgeS005G024082Y ^ 2) = N3.frac (32790674436114449183952100000000000000) (52604120108749978829559948098890574161) := hBridge15.trans hBridge14
  have hInt17 : (328775750679687367684749675618066088506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52604120108749978829559948098890574161 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (328775750679687367684749675618066088506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((9806405152503460610603035164096284245765009 : Int) * 52604120108749978829559948098890574161 + (32790674436114449183952100000000000000 : Int) * 328775750679687367684749675618066088506250000) * (328775750679687367684749675618066088506250000 : Int) = (214748120378218768010303660164096284245765009 : Int) * 328775750679687367684749675618066088506250000 * 52604120108749978829559948098890574161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G024082P01U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = N3.frac (214748120378218768010303660164096284245765009) (328775750679687367684749675618066088506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082P01LogArgument = N3.frac (214748120378218768010303660164096284245765009) (328775750679687367684749675618066088506250000) := by simp only [q11EdgeS005G024082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (328775750679687367684749675618066088506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (328775750679687367684749675618066088506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (214748120378218768010303660164096284245765009 : Int) * 328775750679687367684749675618066088506250000 = (214748120378218768010303660164096284245765009 : Int) * 328775750679687367684749675618066088506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G024082P01U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = q11EdgeS005G024082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G024082P01AtanArgument_exact : q11EdgeS005G024082P01U / q11EdgeS005G024082Y = q11EdgeS005G024082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G024082P01U = N3.frac (-3131518026852705283753) (18132174460877199702500) := by simp only [q11EdgeS005G024082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (18132174460877199702500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5726314210390000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3131518026852705283753 : Int) * 7252869784350879881 * (14315785525975000000000 : Int) = (-3131518026852705283753 : Int) * 18132174460877199702500 * (5726314210390000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P01U / q11EdgeS005G024082Y) = N3.frac (-3131518026852705283753) (14315785525975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G024082P01AtanArgument = N3.frac (-3131518026852705283753) (14315785525975000000000) := by simp only [q11EdgeS005G024082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3131518026852705283753 : Int) * 14315785525975000000000 = (-3131518026852705283753 : Int) * 14315785525975000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P01U / q11EdgeS005G024082Y) = q11EdgeS005G024082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G024082P01LogK : Int := -1
def q11EdgeS005G024082P01LogDown : Rat := ((1436347144889 : Rat) / 1099511627776)
def q11EdgeS005G024082P01LogUp : Rat := ((718173572445 : Rat) / 549755813888)
def q11EdgeS005G024082P01LogY : Rat := ((336835517113 : Rat) / 2535858772665)
theorem q11EdgeS005G024082P01LogK_exact : logRed q11EdgeS005G024082P01LogArgument = q11EdgeS005G024082P01LogK := by
  have hBridge1 : q11EdgeS005G024082P01LogArgument = N3.frac (214748120378218768010303660164096284245765009) (328775750679687367684749675618066088506250000) := by simp only [q11EdgeS005G024082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (328775750679687367684749675618066088506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (133683872316109016940342586687917136525823889 : Int) * 214748120378218768010303660164096284245765009 + (-87318971199720797259388862314551660553662050 : Int) * 328775750679687367684749675618066088506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G024082P01LogArgument.num = (214748120378218768010303660164096284245765009 : Int) ∧ q11EdgeS005G024082P01LogArgument.den = (328775750679687367684749675618066088506250000 : Nat) := N3.canonical hInt2 (133683872316109016940342586687917136525823889) (-87318971199720797259388862314551660553662050) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 214748120378218768010303660164096284245765009 := by decide +kernel
  have hInt6 : (214748120378218768010303660164096284245765009 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 214748120378218768010303660164096284245765009 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 328775750679687367684749675618066088506250000 := by decide +kernel
  have hInt9 : (328775750679687367684749675618066088506250000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 328775750679687367684749675618066088506250000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (328775750679687367684749675618066088506250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (328775750679687367684749675618066088506250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (214748120378218768010303660164096284245765009 : Int) * 1 * (328775750679687367684749675618066088506250000 : Int) = (214748120378218768010303660164096284245765009 : Int) * 328775750679687367684749675618066088506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P01LogArgument / pow2z (0 : Int)) = N3.frac (214748120378218768010303660164096284245765009) (328775750679687367684749675618066088506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (328775750679687367684749675618066088506250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (214748120378218768010303660164096284245765009 : Int) * 3 ≤ (4 : Int) * 328775750679687367684749675618066088506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G024082P01LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (328775750679687367684749675618066088506250000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (214748120378218768010303660164096284245765009 : Int) * 3 < (2 : Int) * 328775750679687367684749675618066088506250000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G024082P01LogArgument / pow2z (0 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 147 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G024082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G024082P01LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 214748120378218768010303660164096284245765009 : Int) - (Nat.log2 328775750679687367684749675618066088506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G024082P01LogArgument 0 he hBridge42 hBridge46
theorem q11EdgeS005G024082P01LogDown_exact : rdn (q11EdgeS005G024082P01LogArgument / pow2z q11EdgeS005G024082P01LogK) = q11EdgeS005G024082P01LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G024082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G024082P01LogK]
  have hBridge9 : pow2z q11EdgeS005G024082P01LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G024082P01LogArgument = N3.frac (214748120378218768010303660164096284245765009) (328775750679687367684749675618066088506250000) := by simp only [q11EdgeS005G024082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (328775750679687367684749675618066088506250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (164387875339843683842374837809033044253125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (214748120378218768010303660164096284245765009 : Int) * 2 * (164387875339843683842374837809033044253125000 : Int) = (214748120378218768010303660164096284245765009 : Int) * 328775750679687367684749675618066088506250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082P01LogArgument / pow2z q11EdgeS005G024082P01LogK) = N3.frac (214748120378218768010303660164096284245765009) (164387875339843683842374837809033044253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (164387875339843683842374837809033044253125000 : Nat) := by decide +kernel
  have hInt18 : (1436347144889 : Int) * 164387875339843683842374837809033044253125000 ≤ (214748120378218768010303660164096284245765009 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (214748120378218768010303660164096284245765009 : Int) * 1099511627776 < ((1436347144889 : Int)+1) * 164387875339843683842374837809033044253125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G024082P01LogArgument / pow2z q11EdgeS005G024082P01LogK)) = N3.frac (1436347144889) 1099511627776 := root129_rdn_cert (1436347144889 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G024082P01LogDown = N3.frac (1436347144889) (1099511627776) := by simp only [q11EdgeS005G024082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1436347144889 : Int) * 1099511627776 = (1436347144889 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G024082P01LogArgument / pow2z q11EdgeS005G024082P01LogK)) = q11EdgeS005G024082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G024082P01LogUp_exact : rup (q11EdgeS005G024082P01LogArgument / pow2z q11EdgeS005G024082P01LogK) = q11EdgeS005G024082P01LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G024082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G024082P01LogK]
  have hBridge16 : pow2z q11EdgeS005G024082P01LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G024082P01LogArgument = N3.frac (214748120378218768010303660164096284245765009) (328775750679687367684749675618066088506250000) := by simp only [q11EdgeS005G024082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (328775750679687367684749675618066088506250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (164387875339843683842374837809033044253125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (214748120378218768010303660164096284245765009 : Int) * 2 * (164387875339843683842374837809033044253125000 : Int) = (214748120378218768010303660164096284245765009 : Int) * 328775750679687367684749675618066088506250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G024082P01LogArgument / pow2z q11EdgeS005G024082P01LogK) = N3.frac (214748120378218768010303660164096284245765009) (164387875339843683842374837809033044253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (164387875339843683842374837809033044253125000 : Nat) := by decide +kernel
  have hInt25 : ((1436347144890 : Int)-1) * 164387875339843683842374837809033044253125000 < (214748120378218768010303660164096284245765009 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (214748120378218768010303660164096284245765009 : Int) * 1099511627776 ≤ (1436347144890 : Int) * 164387875339843683842374837809033044253125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G024082P01LogArgument / pow2z q11EdgeS005G024082P01LogK)) = N3.frac (1436347144890) 1099511627776 := root129_rup_cert (1436347144890 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G024082P01LogUp = N3.frac (718173572445) (549755813888) := by simp only [q11EdgeS005G024082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1436347144890 : Int) * 549755813888 = (718173572445 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G024082P01LogArgument / pow2z q11EdgeS005G024082P01LogK)) = q11EdgeS005G024082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G024082P01LogY_exact : logCoordinate q11EdgeS005G024082P01LogDown = q11EdgeS005G024082P01LogY := by
  have hBridge1 : q11EdgeS005G024082P01LogDown = N3.frac (1436347144889) (1099511627776) := by simp only [q11EdgeS005G024082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1436347144889 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (336835517113 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082P01LogDown - (1 : Rat)) = N3.frac (336835517113) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1436347144889 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2535858772665 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P01LogDown + (1 : Rat)) = N3.frac (2535858772665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (336835517113 : Int) * 1099511627776 * (2535858772665 : Int) = (336835517113 : Int) * 1099511627776 * (2535858772665 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G024082P01LogDown - (1 : Rat)) / (q11EdgeS005G024082P01LogDown + (1 : Rat))) = N3.frac (336835517113) (2535858772665) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G024082P01LogDown = ((q11EdgeS005G024082P01LogDown - (1 : Rat)) / (q11EdgeS005G024082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G024082P01LogDown = N3.frac (336835517113) (2535858772665) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G024082P01LogY = N3.frac (336835517113) (2535858772665) := by simp only [q11EdgeS005G024082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (336835517113 : Int) * 2535858772665 = (336835517113 : Int) * 2535858772665 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G024082P01LogDown = q11EdgeS005G024082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G024082P01LogH0 : Rat := ((283918705855916818638558187204959392415829922282214453214152668348180358372968688929089973919865541340835584137405005774835956 : Rat) / 282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375)
def q11EdgeS005G024082P01LogH1 : Rat := ((14787003569845748287766907461747843336448457382252098388101798856133827709850903216323712264979414149 : Rat) / 43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375)
def q11EdgeS005G024082P01LogH2 : Rat := ((1382496651232883972254903163026880166507748480930220838761307088925514452896 : Rat) / 6825270201671280484295412149908327688046302973476949511859219187105888609375)
def q11EdgeS005G024082P01LogH3 : Rat := ((153736056000119824438399190642461421814333095434909 : Rat) / 1061377123722546502458323096044511312129563020399375)
def q11EdgeS005G024082P01LogH4 : Rat := ((2657685198304499285404348 : Rat) / 23578792287974147221074825)
def q11EdgeS005G024082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P01LogP1 : Rat := ((113458165588782115854769 : Rat) / 6430579714902040151202225)
def q11EdgeS005G024082P01LogP2 : Rat := ((12872755338771502246063374428188625043500043361 : Rat) / 41352355469709603991882718027708232940112844950625)
def q11EdgeS005G024082P01LogP3 : Rat := ((1460519206810216124374387738661027894539718865821777937488777078638609 : Rat) / 265919618246933005881639434412012767066739076888712318643865682614515140625)
def q11EdgeS005G024082P01LogP4 : Rat := ((165707830011870213557177801029196472942568326940660919536729937750992538266191022408880176321 : Rat) / 1710017302893221802990614630704666768467360719214418097667512629090556109456053331157881558687890625)
def q11EdgeS005G024082P01LogP5 : Rat := ((18800906416844529416446851478620852937610740659398344866630030791214306784713157133049948619423809994267398348724849 : Rat) / 10996402580116649900874173757724759698609568604027918374160131753108807925986925092911545866449508781508124069452143056640625)
def q11EdgeS005G024082P01LogP6 : Rat := ((2133116353461542857975806221806933268476295986745908989390660328231759664611372616010232144891074597503891997229518777741758966416825454881 : Rat) / 70713243368594585252250532618898754768026005314481609870195527748501382221542630396474223462839090165560579065204244390534982113311920557363525390625)
theorem q11EdgeS005G024082P01LogH6_exact : hsum (q11EdgeS005G024082P01LogY ^ 2) 6 0 = q11EdgeS005G024082P01LogH6 := by
  have hBridge1 : q11EdgeS005G024082P01LogY = N3.frac (336835517113) (2535858772665) := by simp only [q11EdgeS005G024082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336835517113 : Int) * (336835517113 : Int) * (6430579714902040151202225 : Int) = (113458165588782115854769 : Int) * 2535858772665 * 2535858772665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) = N3.frac (113458165588782115854769) (6430579714902040151202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P01LogY ^ 2) = (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) := pow_two q11EdgeS005G024082P01LogY
  have hBridge8 : (q11EdgeS005G024082P01LogY ^ 2) = N3.frac (113458165588782115854769) (6430579714902040151202225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G024082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G024082P01LogH5_exact : hsum (q11EdgeS005G024082P01LogY ^ 2) 5 1 = q11EdgeS005G024082P01LogH5 := by
  have hBridge1 : q11EdgeS005G024082P01LogY = N3.frac (336835517113) (2535858772665) := by simp only [q11EdgeS005G024082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336835517113 : Int) * (336835517113 : Int) * (6430579714902040151202225 : Int) = (113458165588782115854769 : Int) * 2535858772665 * 2535858772665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) = N3.frac (113458165588782115854769) (6430579714902040151202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P01LogY ^ 2) = (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) := pow_two q11EdgeS005G024082P01LogY
  have hBridge8 : (q11EdgeS005G024082P01LogY ^ 2) = N3.frac (113458165588782115854769) (6430579714902040151202225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113458165588782115854769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6430579714902040151202225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH6)) = q11EdgeS005G024082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P01LogY ^ 2) 5 0 q11EdgeS005G024082P01LogH6 q11EdgeS005G024082P01LogH5 q11EdgeS005G024082P01LogH6_exact hBridge32
theorem q11EdgeS005G024082P01LogH4_exact : hsum (q11EdgeS005G024082P01LogY ^ 2) 4 2 = q11EdgeS005G024082P01LogH4 := by
  have hBridge1 : q11EdgeS005G024082P01LogY = N3.frac (336835517113) (2535858772665) := by simp only [q11EdgeS005G024082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336835517113 : Int) * (336835517113 : Int) * (6430579714902040151202225 : Int) = (113458165588782115854769 : Int) * 2535858772665 * 2535858772665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) = N3.frac (113458165588782115854769) (6430579714902040151202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P01LogY ^ 2) = (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) := pow_two q11EdgeS005G024082P01LogY
  have hBridge8 : (q11EdgeS005G024082P01LogY ^ 2) = N3.frac (113458165588782115854769) (6430579714902040151202225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P01LogH4 = N3.frac (2657685198304499285404348) (23578792287974147221074825) := by simp only [q11EdgeS005G024082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (70736376863922441663224475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113458165588782115854769 : Int) * (1 : Int) * (70736376863922441663224475 : Int) = (113458165588782115854769 : Int) * 6430579714902040151202225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH5) = N3.frac (113458165588782115854769) (70736376863922441663224475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (70736376863922441663224475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23578792287974147221074825 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 70736376863922441663224475 + (113458165588782115854769 : Int) * 9) * (23578792287974147221074825 : Int) = (2657685198304499285404348 : Int) * 9 * 70736376863922441663224475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH5)) = N3.frac (2657685198304499285404348) (23578792287974147221074825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23578792287974147221074825 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23578792287974147221074825 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2657685198304499285404348 : Int) * 23578792287974147221074825 = (2657685198304499285404348 : Int) * 23578792287974147221074825 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH5)) = q11EdgeS005G024082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P01LogY ^ 2) 4 1 q11EdgeS005G024082P01LogH5 q11EdgeS005G024082P01LogH4 q11EdgeS005G024082P01LogH5_exact hBridge32
theorem q11EdgeS005G024082P01LogH3_exact : hsum (q11EdgeS005G024082P01LogY ^ 2) 3 3 = q11EdgeS005G024082P01LogH3 := by
  have hBridge1 : q11EdgeS005G024082P01LogY = N3.frac (336835517113) (2535858772665) := by simp only [q11EdgeS005G024082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336835517113 : Int) * (336835517113 : Int) * (6430579714902040151202225 : Int) = (113458165588782115854769 : Int) * 2535858772665 * 2535858772665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) = N3.frac (113458165588782115854769) (6430579714902040151202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P01LogY ^ 2) = (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) := pow_two q11EdgeS005G024082P01LogY
  have hBridge8 : (q11EdgeS005G024082P01LogY ^ 2) = N3.frac (113458165588782115854769) (6430579714902040151202225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P01LogH3 = N3.frac (153736056000119824438399190642461421814333095434909) (1061377123722546502458323096044511312129563020399375) := by simp only [q11EdgeS005G024082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P01LogH4 = N3.frac (2657685198304499285404348) (23578792287974147221074825) := by simp only [q11EdgeS005G024082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23578792287974147221074825 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (151625303388935214636903299434930187447080431485625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113458165588782115854769 : Int) * (2657685198304499285404348 : Int) * (151625303388935214636903299434930187447080431485625 : Int) = (301536087312087114499413029647319195321809135612 : Int) * 6430579714902040151202225 * 23578792287974147221074825 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH4) = N3.frac (301536087312087114499413029647319195321809135612) (151625303388935214636903299434930187447080431485625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (151625303388935214636903299434930187447080431485625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1061377123722546502458323096044511312129563020399375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 151625303388935214636903299434930187447080431485625 + (301536087312087114499413029647319195321809135612 : Int) * 7) * (1061377123722546502458323096044511312129563020399375 : Int) = (153736056000119824438399190642461421814333095434909 : Int) * 7 * 151625303388935214636903299434930187447080431485625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH4)) = N3.frac (153736056000119824438399190642461421814333095434909) (1061377123722546502458323096044511312129563020399375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1061377123722546502458323096044511312129563020399375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1061377123722546502458323096044511312129563020399375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (153736056000119824438399190642461421814333095434909 : Int) * 1061377123722546502458323096044511312129563020399375 = (153736056000119824438399190642461421814333095434909 : Int) * 1061377123722546502458323096044511312129563020399375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH4)) = q11EdgeS005G024082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P01LogY ^ 2) 3 2 q11EdgeS005G024082P01LogH4 q11EdgeS005G024082P01LogH3 q11EdgeS005G024082P01LogH4_exact hBridge32
theorem q11EdgeS005G024082P01LogH2_exact : hsum (q11EdgeS005G024082P01LogY ^ 2) 2 4 = q11EdgeS005G024082P01LogH2 := by
  have hBridge1 : q11EdgeS005G024082P01LogY = N3.frac (336835517113) (2535858772665) := by simp only [q11EdgeS005G024082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336835517113 : Int) * (336835517113 : Int) * (6430579714902040151202225 : Int) = (113458165588782115854769 : Int) * 2535858772665 * 2535858772665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) = N3.frac (113458165588782115854769) (6430579714902040151202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P01LogY ^ 2) = (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) := pow_two q11EdgeS005G024082P01LogY
  have hBridge8 : (q11EdgeS005G024082P01LogY ^ 2) = N3.frac (113458165588782115854769) (6430579714902040151202225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P01LogH2 = N3.frac (1382496651232883972254903163026880166507748480930220838761307088925514452896) (6825270201671280484295412149908327688046302973476949511859219187105888609375) := by simp only [q11EdgeS005G024082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P01LogH3 = N3.frac (153736056000119824438399190642461421814333095434909) (1061377123722546502458323096044511312129563020399375) := by simp only [q11EdgeS005G024082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1061377123722546502458323096044511312129563020399375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6825270201671280484295412149908327688046302973476949511859219187105888609375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113458165588782115854769 : Int) * (153736056000119824438399190642461421814333095434909 : Int) * (6825270201671280484295412149908327688046302973476949511859219187105888609375 : Int) = (17442610898627875395820733045214628898487886234830936389463251504336731021 : Int) * 6430579714902040151202225 * 1061377123722546502458323096044511312129563020399375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH3) = N3.frac (17442610898627875395820733045214628898487886234830936389463251504336731021) (6825270201671280484295412149908327688046302973476949511859219187105888609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6825270201671280484295412149908327688046302973476949511859219187105888609375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6825270201671280484295412149908327688046302973476949511859219187105888609375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6825270201671280484295412149908327688046302973476949511859219187105888609375 + (17442610898627875395820733045214628898487886234830936389463251504336731021 : Int) * 5) * (6825270201671280484295412149908327688046302973476949511859219187105888609375 : Int) = (1382496651232883972254903163026880166507748480930220838761307088925514452896 : Int) * 5 * 6825270201671280484295412149908327688046302973476949511859219187105888609375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH3)) = N3.frac (1382496651232883972254903163026880166507748480930220838761307088925514452896) (6825270201671280484295412149908327688046302973476949511859219187105888609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6825270201671280484295412149908327688046302973476949511859219187105888609375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6825270201671280484295412149908327688046302973476949511859219187105888609375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1382496651232883972254903163026880166507748480930220838761307088925514452896 : Int) * 6825270201671280484295412149908327688046302973476949511859219187105888609375 = (1382496651232883972254903163026880166507748480930220838761307088925514452896 : Int) * 6825270201671280484295412149908327688046302973476949511859219187105888609375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH3)) = q11EdgeS005G024082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P01LogY ^ 2) 2 3 q11EdgeS005G024082P01LogH3 q11EdgeS005G024082P01LogH2 q11EdgeS005G024082P01LogH3_exact hBridge32
theorem q11EdgeS005G024082P01LogH1_exact : hsum (q11EdgeS005G024082P01LogY ^ 2) 1 5 = q11EdgeS005G024082P01LogH1 := by
  have hBridge1 : q11EdgeS005G024082P01LogY = N3.frac (336835517113) (2535858772665) := by simp only [q11EdgeS005G024082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336835517113 : Int) * (336835517113 : Int) * (6430579714902040151202225 : Int) = (113458165588782115854769 : Int) * 2535858772665 * 2535858772665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) = N3.frac (113458165588782115854769) (6430579714902040151202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P01LogY ^ 2) = (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) := pow_two q11EdgeS005G024082P01LogY
  have hBridge8 : (q11EdgeS005G024082P01LogY ^ 2) = N3.frac (113458165588782115854769) (6430579714902040151202225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P01LogH1 = N3.frac (14787003569845748287766907461747843336448457382252098388101798856133827709850903216323712264979414149) (43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375) := by simp only [q11EdgeS005G024082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P01LogH2 = N3.frac (1382496651232883972254903163026880166507748480930220838761307088925514452896) (6825270201671280484295412149908327688046302973476949511859219187105888609375) := by simp only [q11EdgeS005G024082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6825270201671280484295412149908327688046302973476949511859219187105888609375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113458165588782115854769 : Int) * (1382496651232883972254903163026880166507748480930220838761307088925514452896 : Int) * (43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375 : Int) = (156855533981517306624982287941249872894371228973187996946413029470180995615780271972947818427461024 : Int) * 6430579714902040151202225 * 6825270201671280484295412149908327688046302973476949511859219187105888609375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH2) = N3.frac (156855533981517306624982287941249872894371228973187996946413029470180995615780271972947818427461024) (43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375 + (156855533981517306624982287941249872894371228973187996946413029470180995615780271972947818427461024 : Int) * 3) * (43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375 : Int) = (14787003569845748287766907461747843336448457382252098388101798856133827709850903216323712264979414149 : Int) * 3 * 43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH2)) = N3.frac (14787003569845748287766907461747843336448457382252098388101798856133827709850903216323712264979414149) (43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14787003569845748287766907461747843336448457382252098388101798856133827709850903216323712264979414149 : Int) * 43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375 = (14787003569845748287766907461747843336448457382252098388101798856133827709850903216323712264979414149 : Int) * 43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH2)) = q11EdgeS005G024082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P01LogY ^ 2) 1 4 q11EdgeS005G024082P01LogH2 q11EdgeS005G024082P01LogH1 q11EdgeS005G024082P01LogH2_exact hBridge32
theorem q11EdgeS005G024082P01LogH0_exact : hsum (q11EdgeS005G024082P01LogY ^ 2) 0 6 = q11EdgeS005G024082P01LogH0 := by
  have hBridge1 : q11EdgeS005G024082P01LogY = N3.frac (336835517113) (2535858772665) := by simp only [q11EdgeS005G024082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (336835517113 : Int) * (336835517113 : Int) * (6430579714902040151202225 : Int) = (113458165588782115854769 : Int) * 2535858772665 * 2535858772665 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) = N3.frac (113458165588782115854769) (6430579714902040151202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P01LogY ^ 2) = (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) := pow_two q11EdgeS005G024082P01LogY
  have hBridge8 : (q11EdgeS005G024082P01LogY ^ 2) = N3.frac (113458165588782115854769) (6430579714902040151202225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P01LogH0 = N3.frac (283918705855916818638558187204959392415829922282214453214152668348180358372968688929089973919865541340835584137405005774835956) (282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375) := by simp only [q11EdgeS005G024082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P01LogH1 = N3.frac (14787003569845748287766907461747843336448457382252098388101798856133827709850903216323712264979414149) (43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375) := by simp only [q11EdgeS005G024082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (113458165588782115854769 : Int) * (14787003569845748287766907461747843336448457382252098388101798856133827709850903216323712264979414149 : Int) * (282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375 : Int) = (1677706299589471182787727423357226818184328112164548277375953351720954939304278211026963347661482615460399688133333987726581 : Int) * 6430579714902040151202225 * 43890444107592692943425775521419780390662258459836731173466157479990940142705368833052293339655859375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH1) = N3.frac (1677706299589471182787727423357226818184328112164548277375953351720954939304278211026963347661482615460399688133333987726581) (282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375 + (1677706299589471182787727423357226818184328112164548277375953351720954939304278211026963347661482615460399688133333987726581 : Int) * 1) * (282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375 : Int) = (283918705855916818638558187204959392415829922282214453214152668348180358372968688929089973919865541340835584137405005774835956 : Int) * 1 * 282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH1)) = N3.frac (283918705855916818638558187204959392415829922282214453214152668348180358372968688929089973919865541340835584137405005774835956) (282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (283918705855916818638558187204959392415829922282214453214152668348180358372968688929089973919865541340835584137405005774835956 : Int) * 282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375 = (283918705855916818638558187204959392415829922282214453214152668348180358372968688929089973919865541340835584137405005774835956 : Int) * 282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P01LogY ^ 2) * q11EdgeS005G024082P01LogH1)) = q11EdgeS005G024082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P01LogY ^ 2) 0 5 q11EdgeS005G024082P01LogH1 q11EdgeS005G024082P01LogH0 q11EdgeS005G024082P01LogH1_exact hBridge32
theorem q11EdgeS005G024082P01LogP0_exact : (q11EdgeS005G024082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P01LogP0 := by
  have hBridge1 : q11EdgeS005G024082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G024082P01LogP1_exact : (q11EdgeS005G024082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P01LogP1 := by
  have hBridge1 : q11EdgeS005G024082P01LogP1 = N3.frac (113458165588782115854769) (6430579714902040151202225) := by simp only [q11EdgeS005G024082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P01LogY = N3.frac (336835517113) (2535858772665) := by simp only [q11EdgeS005G024082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336835517113 : Int) * (336835517113 : Int) * (6430579714902040151202225 : Int) = (113458165588782115854769 : Int) * 2535858772665 * 2535858772665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) = N3.frac (113458165588782115854769) (6430579714902040151202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P01LogY ^ 2) = (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) := pow_two q11EdgeS005G024082P01LogY
  have hBridge10 : (q11EdgeS005G024082P01LogY ^ 2) = N3.frac (113458165588782115854769) (6430579714902040151202225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (113458165588782115854769 : Int) * (6430579714902040151202225 : Int) = (113458165588782115854769 : Int) * 1 * 6430579714902040151202225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P01LogP0 * (q11EdgeS005G024082P01LogY ^ 2)) = N3.frac (113458165588782115854769) (6430579714902040151202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (113458165588782115854769 : Int) * 6430579714902040151202225 = (113458165588782115854769 : Int) * 6430579714902040151202225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P01LogP0 * (q11EdgeS005G024082P01LogY ^ 2)) = q11EdgeS005G024082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P01LogY ^ 2) 0 q11EdgeS005G024082P01LogP0 q11EdgeS005G024082P01LogP1 q11EdgeS005G024082P01LogP0_exact hBridge19
theorem q11EdgeS005G024082P01LogP2_exact : (q11EdgeS005G024082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P01LogP2 := by
  have hBridge1 : q11EdgeS005G024082P01LogP2 = N3.frac (12872755338771502246063374428188625043500043361) (41352355469709603991882718027708232940112844950625) := by simp only [q11EdgeS005G024082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P01LogP1 = N3.frac (113458165588782115854769) (6430579714902040151202225) := by simp only [q11EdgeS005G024082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P01LogY = N3.frac (336835517113) (2535858772665) := by simp only [q11EdgeS005G024082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336835517113 : Int) * (336835517113 : Int) * (6430579714902040151202225 : Int) = (113458165588782115854769 : Int) * 2535858772665 * 2535858772665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) = N3.frac (113458165588782115854769) (6430579714902040151202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P01LogY ^ 2) = (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) := pow_two q11EdgeS005G024082P01LogY
  have hBridge10 : (q11EdgeS005G024082P01LogY ^ 2) = N3.frac (113458165588782115854769) (6430579714902040151202225) := hBridge9.trans hBridge8
  have hInt11 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (41352355469709603991882718027708232940112844950625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (113458165588782115854769 : Int) * (113458165588782115854769 : Int) * (41352355469709603991882718027708232940112844950625 : Int) = (12872755338771502246063374428188625043500043361 : Int) * 6430579714902040151202225 * 6430579714902040151202225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P01LogP1 * (q11EdgeS005G024082P01LogY ^ 2)) = N3.frac (12872755338771502246063374428188625043500043361) (41352355469709603991882718027708232940112844950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41352355469709603991882718027708232940112844950625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (41352355469709603991882718027708232940112844950625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12872755338771502246063374428188625043500043361 : Int) * 41352355469709603991882718027708232940112844950625 = (12872755338771502246063374428188625043500043361 : Int) * 41352355469709603991882718027708232940112844950625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P01LogP1 * (q11EdgeS005G024082P01LogY ^ 2)) = q11EdgeS005G024082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P01LogY ^ 2) 1 q11EdgeS005G024082P01LogP1 q11EdgeS005G024082P01LogP2 q11EdgeS005G024082P01LogP1_exact hBridge19
theorem q11EdgeS005G024082P01LogP3_exact : (q11EdgeS005G024082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P01LogP3 := by
  have hBridge1 : q11EdgeS005G024082P01LogP3 = N3.frac (1460519206810216124374387738661027894539718865821777937488777078638609) (265919618246933005881639434412012767066739076888712318643865682614515140625) := by simp only [q11EdgeS005G024082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P01LogP2 = N3.frac (12872755338771502246063374428188625043500043361) (41352355469709603991882718027708232940112844950625) := by simp only [q11EdgeS005G024082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P01LogY = N3.frac (336835517113) (2535858772665) := by simp only [q11EdgeS005G024082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336835517113 : Int) * (336835517113 : Int) * (6430579714902040151202225 : Int) = (113458165588782115854769 : Int) * 2535858772665 * 2535858772665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) = N3.frac (113458165588782115854769) (6430579714902040151202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P01LogY ^ 2) = (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) := pow_two q11EdgeS005G024082P01LogY
  have hBridge10 : (q11EdgeS005G024082P01LogY ^ 2) = N3.frac (113458165588782115854769) (6430579714902040151202225) := hBridge9.trans hBridge8
  have hInt11 : (41352355469709603991882718027708232940112844950625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (265919618246933005881639434412012767066739076888712318643865682614515140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12872755338771502246063374428188625043500043361 : Int) * (113458165588782115854769 : Int) * (265919618246933005881639434412012767066739076888712318643865682614515140625 : Int) = (1460519206810216124374387738661027894539718865821777937488777078638609 : Int) * 41352355469709603991882718027708232940112844950625 * 6430579714902040151202225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P01LogP2 * (q11EdgeS005G024082P01LogY ^ 2)) = N3.frac (1460519206810216124374387738661027894539718865821777937488777078638609) (265919618246933005881639434412012767066739076888712318643865682614515140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (265919618246933005881639434412012767066739076888712318643865682614515140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (265919618246933005881639434412012767066739076888712318643865682614515140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1460519206810216124374387738661027894539718865821777937488777078638609 : Int) * 265919618246933005881639434412012767066739076888712318643865682614515140625 = (1460519206810216124374387738661027894539718865821777937488777078638609 : Int) * 265919618246933005881639434412012767066739076888712318643865682614515140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P01LogP2 * (q11EdgeS005G024082P01LogY ^ 2)) = q11EdgeS005G024082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P01LogY ^ 2) 2 q11EdgeS005G024082P01LogP2 q11EdgeS005G024082P01LogP3 q11EdgeS005G024082P01LogP2_exact hBridge19
theorem q11EdgeS005G024082P01LogP4_exact : (q11EdgeS005G024082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P01LogP4 := by
  have hBridge1 : q11EdgeS005G024082P01LogP4 = N3.frac (165707830011870213557177801029196472942568326940660919536729937750992538266191022408880176321) (1710017302893221802990614630704666768467360719214418097667512629090556109456053331157881558687890625) := by simp only [q11EdgeS005G024082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P01LogP3 = N3.frac (1460519206810216124374387738661027894539718865821777937488777078638609) (265919618246933005881639434412012767066739076888712318643865682614515140625) := by simp only [q11EdgeS005G024082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P01LogY = N3.frac (336835517113) (2535858772665) := by simp only [q11EdgeS005G024082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336835517113 : Int) * (336835517113 : Int) * (6430579714902040151202225 : Int) = (113458165588782115854769 : Int) * 2535858772665 * 2535858772665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) = N3.frac (113458165588782115854769) (6430579714902040151202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P01LogY ^ 2) = (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) := pow_two q11EdgeS005G024082P01LogY
  have hBridge10 : (q11EdgeS005G024082P01LogY ^ 2) = N3.frac (113458165588782115854769) (6430579714902040151202225) := hBridge9.trans hBridge8
  have hInt11 : (265919618246933005881639434412012767066739076888712318643865682614515140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1710017302893221802990614630704666768467360719214418097667512629090556109456053331157881558687890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1460519206810216124374387738661027894539718865821777937488777078638609 : Int) * (113458165588782115854769 : Int) * (1710017302893221802990614630704666768467360719214418097667512629090556109456053331157881558687890625 : Int) = (165707830011870213557177801029196472942568326940660919536729937750992538266191022408880176321 : Int) * 265919618246933005881639434412012767066739076888712318643865682614515140625 * 6430579714902040151202225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P01LogP3 * (q11EdgeS005G024082P01LogY ^ 2)) = N3.frac (165707830011870213557177801029196472942568326940660919536729937750992538266191022408880176321) (1710017302893221802990614630704666768467360719214418097667512629090556109456053331157881558687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1710017302893221802990614630704666768467360719214418097667512629090556109456053331157881558687890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1710017302893221802990614630704666768467360719214418097667512629090556109456053331157881558687890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (165707830011870213557177801029196472942568326940660919536729937750992538266191022408880176321 : Int) * 1710017302893221802990614630704666768467360719214418097667512629090556109456053331157881558687890625 = (165707830011870213557177801029196472942568326940660919536729937750992538266191022408880176321 : Int) * 1710017302893221802990614630704666768467360719214418097667512629090556109456053331157881558687890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P01LogP3 * (q11EdgeS005G024082P01LogY ^ 2)) = q11EdgeS005G024082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P01LogY ^ 2) 3 q11EdgeS005G024082P01LogP3 q11EdgeS005G024082P01LogP4 q11EdgeS005G024082P01LogP3_exact hBridge19
theorem q11EdgeS005G024082P01LogP5_exact : (q11EdgeS005G024082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P01LogP5 := by
  have hBridge1 : q11EdgeS005G024082P01LogP5 = N3.frac (18800906416844529416446851478620852937610740659398344866630030791214306784713157133049948619423809994267398348724849) (10996402580116649900874173757724759698609568604027918374160131753108807925986925092911545866449508781508124069452143056640625) := by simp only [q11EdgeS005G024082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P01LogP4 = N3.frac (165707830011870213557177801029196472942568326940660919536729937750992538266191022408880176321) (1710017302893221802990614630704666768467360719214418097667512629090556109456053331157881558687890625) := by simp only [q11EdgeS005G024082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P01LogY = N3.frac (336835517113) (2535858772665) := by simp only [q11EdgeS005G024082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336835517113 : Int) * (336835517113 : Int) * (6430579714902040151202225 : Int) = (113458165588782115854769 : Int) * 2535858772665 * 2535858772665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) = N3.frac (113458165588782115854769) (6430579714902040151202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P01LogY ^ 2) = (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) := pow_two q11EdgeS005G024082P01LogY
  have hBridge10 : (q11EdgeS005G024082P01LogY ^ 2) = N3.frac (113458165588782115854769) (6430579714902040151202225) := hBridge9.trans hBridge8
  have hInt11 : (1710017302893221802990614630704666768467360719214418097667512629090556109456053331157881558687890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10996402580116649900874173757724759698609568604027918374160131753108807925986925092911545866449508781508124069452143056640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (165707830011870213557177801029196472942568326940660919536729937750992538266191022408880176321 : Int) * (113458165588782115854769 : Int) * (10996402580116649900874173757724759698609568604027918374160131753108807925986925092911545866449508781508124069452143056640625 : Int) = (18800906416844529416446851478620852937610740659398344866630030791214306784713157133049948619423809994267398348724849 : Int) * 1710017302893221802990614630704666768467360719214418097667512629090556109456053331157881558687890625 * 6430579714902040151202225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P01LogP4 * (q11EdgeS005G024082P01LogY ^ 2)) = N3.frac (18800906416844529416446851478620852937610740659398344866630030791214306784713157133049948619423809994267398348724849) (10996402580116649900874173757724759698609568604027918374160131753108807925986925092911545866449508781508124069452143056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10996402580116649900874173757724759698609568604027918374160131753108807925986925092911545866449508781508124069452143056640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10996402580116649900874173757724759698609568604027918374160131753108807925986925092911545866449508781508124069452143056640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18800906416844529416446851478620852937610740659398344866630030791214306784713157133049948619423809994267398348724849 : Int) * 10996402580116649900874173757724759698609568604027918374160131753108807925986925092911545866449508781508124069452143056640625 = (18800906416844529416446851478620852937610740659398344866630030791214306784713157133049948619423809994267398348724849 : Int) * 10996402580116649900874173757724759698609568604027918374160131753108807925986925092911545866449508781508124069452143056640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P01LogP4 * (q11EdgeS005G024082P01LogY ^ 2)) = q11EdgeS005G024082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P01LogY ^ 2) 4 q11EdgeS005G024082P01LogP4 q11EdgeS005G024082P01LogP5 q11EdgeS005G024082P01LogP4_exact hBridge19
theorem q11EdgeS005G024082P01LogP6_exact : (q11EdgeS005G024082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P01LogP6 := by
  have hBridge1 : q11EdgeS005G024082P01LogP6 = N3.frac (2133116353461542857975806221806933268476295986745908989390660328231759664611372616010232144891074597503891997229518777741758966416825454881) (70713243368594585252250532618898754768026005314481609870195527748501382221542630396474223462839090165560579065204244390534982113311920557363525390625) := by simp only [q11EdgeS005G024082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P01LogP5 = N3.frac (18800906416844529416446851478620852937610740659398344866630030791214306784713157133049948619423809994267398348724849) (10996402580116649900874173757724759698609568604027918374160131753108807925986925092911545866449508781508124069452143056640625) := by simp only [q11EdgeS005G024082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P01LogY = N3.frac (336835517113) (2535858772665) := by simp only [q11EdgeS005G024082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (336835517113 : Int) * (336835517113 : Int) * (6430579714902040151202225 : Int) = (113458165588782115854769 : Int) * 2535858772665 * 2535858772665 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) = N3.frac (113458165588782115854769) (6430579714902040151202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P01LogY ^ 2) = (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) := pow_two q11EdgeS005G024082P01LogY
  have hBridge10 : (q11EdgeS005G024082P01LogY ^ 2) = N3.frac (113458165588782115854769) (6430579714902040151202225) := hBridge9.trans hBridge8
  have hInt11 : (10996402580116649900874173757724759698609568604027918374160131753108807925986925092911545866449508781508124069452143056640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (70713243368594585252250532618898754768026005314481609870195527748501382221542630396474223462839090165560579065204244390534982113311920557363525390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18800906416844529416446851478620852937610740659398344866630030791214306784713157133049948619423809994267398348724849 : Int) * (113458165588782115854769 : Int) * (70713243368594585252250532618898754768026005314481609870195527748501382221542630396474223462839090165560579065204244390534982113311920557363525390625 : Int) = (2133116353461542857975806221806933268476295986745908989390660328231759664611372616010232144891074597503891997229518777741758966416825454881 : Int) * 10996402580116649900874173757724759698609568604027918374160131753108807925986925092911545866449508781508124069452143056640625 * 6430579714902040151202225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P01LogP5 * (q11EdgeS005G024082P01LogY ^ 2)) = N3.frac (2133116353461542857975806221806933268476295986745908989390660328231759664611372616010232144891074597503891997229518777741758966416825454881) (70713243368594585252250532618898754768026005314481609870195527748501382221542630396474223462839090165560579065204244390534982113311920557363525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70713243368594585252250532618898754768026005314481609870195527748501382221542630396474223462839090165560579065204244390534982113311920557363525390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (70713243368594585252250532618898754768026005314481609870195527748501382221542630396474223462839090165560579065204244390534982113311920557363525390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2133116353461542857975806221806933268476295986745908989390660328231759664611372616010232144891074597503891997229518777741758966416825454881 : Int) * 70713243368594585252250532618898754768026005314481609870195527748501382221542630396474223462839090165560579065204244390534982113311920557363525390625 = (2133116353461542857975806221806933268476295986745908989390660328231759664611372616010232144891074597503891997229518777741758966416825454881 : Int) * 70713243368594585252250532618898754768026005314481609870195527748501382221542630396474223462839090165560579065204244390534982113311920557363525390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P01LogP5 * (q11EdgeS005G024082P01LogY ^ 2)) = q11EdgeS005G024082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P01LogY ^ 2) 5 q11EdgeS005G024082P01LogP5 q11EdgeS005G024082P01LogP6 q11EdgeS005G024082P01LogP5_exact hBridge19
def q11EdgeS005G024082P01LogPositive : QI := ⟨((-117073277185 : Rat) / 274877906944), ((-468293108721 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G024082P01LogPositive_exact : logPos q11EdgeS005G024082P01LogArgument q11EdgeS005G024082P01LogK = q11EdgeS005G024082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G024082P01LogArgument q11EdgeS005G024082P01LogK q11EdgeS005G024082P01LogDown q11EdgeS005G024082P01LogUp q11EdgeS005G024082P01LogY q11EdgeS005G024082P01LogH0 q11EdgeS005G024082P01LogP6 q11EdgeS005G024082P01LogPositive
    q11EdgeS005G024082P01LogDown_exact q11EdgeS005G024082P01LogUp_exact q11EdgeS005G024082P01LogY_exact q11EdgeS005G024082P01LogH0_exact q11EdgeS005G024082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P01LogDown = N3.frac (1436347144889) (1099511627776) := by simp only [q11EdgeS005G024082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P01LogUp = N3.frac (718173572445) (549755813888) := by simp only [q11EdgeS005G024082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P01LogY = N3.frac (336835517113) (2535858772665) := by simp only [q11EdgeS005G024082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G024082P01LogH0 = N3.frac (283918705855916818638558187204959392415829922282214453214152668348180358372968688929089973919865541340835584137405005774835956) (282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375) := by simp only [q11EdgeS005G024082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P01LogP6 = N3.frac (2133116353461542857975806221806933268476295986745908989390660328231759664611372616010232144891074597503891997229518777741758966416825454881) (70713243368594585252250532618898754768026005314481609870195527748501382221542630396474223462839090165560579065204244390534982113311920557363525390625) := by simp only [q11EdgeS005G024082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1436347144889 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G024082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2535858772665 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2535858772665 ≤ (336835517113 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G024082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (715723314730651076854165088513736411599751642645707431234774524912072042611790319306997737335764303723261499529178055571211886855615234375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (336835517113 : Int) * (283918705855916818638558187204959392415829922282214453214152668348180358372968688929089973919865541340835584137405005774835956 : Int) * (715723314730651076854165088513736411599751642645707431234774524912072042611790319306997737335764303723261499529178055571211886855615234375 : Int) = (95633904105031482876832583627922357062552362198988306471151658973188118545148567656387659553801593240970033366434235166081620482005715028 : Int) * 2535858772665 * 282240999556327347455770459781602165597645594170049904936776714996459403433664410718063010572204058725375184449271671787109375 := by decide +kernel
  have hBridge21 : (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogH0) = N3.frac (95633904105031482876832583627922357062552362198988306471151658973188118545148567656387659553801593240970033366434235166081620482005715028) (715723314730651076854165088513736411599751642645707431234774524912072042611790319306997737335764303723261499529178055571211886855615234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (715723314730651076854165088513736411599751642645707431234774524912072042611790319306997737335764303723261499529178055571211886855615234375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (715723314730651076854165088513736411599751642645707431234774524912072042611790319306997737335764303723261499529178055571211886855615234375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (95633904105031482876832583627922357062552362198988306471151658973188118545148567656387659553801593240970033366434235166081620482005715028 : Int) * (715723314730651076854165088513736411599751642645707431234774524912072042611790319306997737335764303723261499529178055571211886855615234375 : Int) = (191267808210062965753665167255844714125104724397976612942303317946376237090297135312775319107603186481940066732868470332163240964011430056 : Int) * 1 * 715723314730651076854165088513736411599751642645707431234774524912072042611790319306997737335764303723261499529178055571211886855615234375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogH0)) = N3.frac (191267808210062965753665167255844714125104724397976612942303317946376237090297135312775319107603186481940066732868470332163240964011430056) (715723314730651076854165088513736411599751642645707431234774524912072042611790319306997737335764303723261499529178055571211886855615234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (70713243368594585252250532618898754768026005314481609870195527748501382221542630396474223462839090165560579065204244390534982113311920557363525390625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (179318798539845715163736745076053144449943242621584102556147380959886665913377145840178846653784081423623721679995528187730750684610894822909852225307877197265625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (336835517113 : Int) * (2133116353461542857975806221806933268476295986745908989390660328231759664611372616010232144891074597503891997229518777741758966416825454881 : Int) * (179318798539845715163736745076053144449943242621584102556147380959886665913377145840178846653784081423623721679995528187730750684610894822909852225307877197265625 : Int) = (718509349980415676125092605165421144735896420278404848578638302432479079539307141294534127423560253108481799916907320848789095827215802798703084878553 : Int) * 2535858772665 * 70713243368594585252250532618898754768026005314481609870195527748501382221542630396474223462839090165560579065204244390534982113311920557363525390625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogP6) = N3.frac (718509349980415676125092605165421144735896420278404848578638302432479079539307141294534127423560253108481799916907320848789095827215802798703084878553) (179318798539845715163736745076053144449943242621584102556147380959886665913377145840178846653784081423623721679995528187730750684610894822909852225307877197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2535858772665 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (336835517113 : Int) * (336835517113 : Int) * (6430579714902040151202225 : Int) = (113458165588782115854769 : Int) * 2535858772665 * 2535858772665 := by decide +kernel
  have hBridge36 : (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) = N3.frac (113458165588782115854769) (6430579714902040151202225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G024082P01LogY ^ 2) = (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogY) := pow_two q11EdgeS005G024082P01LogY
  have hBridge38 : (q11EdgeS005G024082P01LogY ^ 2) = N3.frac (113458165588782115854769) (6430579714902040151202225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6430579714902040151202225 - (113458165588782115854769 : Int) * 1) * (6430579714902040151202225 : Int) = (6317121549313258035347456 : Int) * 1 * 6430579714902040151202225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G024082P01LogY ^ 2)) = N3.frac (6317121549313258035347456) (6430579714902040151202225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (179318798539845715163736745076053144449943242621584102556147380959886665913377145840178846653784081423623721679995528187730750684610894822909852225307877197265625 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6430579714902040151202225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (176154980837567966018976392793609331401645957997623272372518817428008999085422503405403146490150133307827637067625381252790470322116580939399275374182400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6317121549313258035347456 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (718509349980415676125092605165421144735896420278404848578638302432479079539307141294534127423560253108481799916907320848789095827215802798703084878553 : Int) * 6430579714902040151202225 * (176154980837567966018976392793609331401645957997623272372518817428008999085422503405403146490150133307827637067625381252790470322116580939399275374182400000000000 : Int) = (718509349980415676125092605165421144735896420278404848578638302432479079539307141294534127423560253108481799916907320848789095827215802798703084878553 : Int) * 179318798539845715163736745076053144449943242621584102556147380959886665913377145840178846653784081423623721679995528187730750684610894822909852225307877197265625 * (6317121549313258035347456 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogP6) / ((1 : Rat) - (q11EdgeS005G024082P01LogY ^ 2))) = N3.frac (718509349980415676125092605165421144735896420278404848578638302432479079539307141294534127423560253108481799916907320848789095827215802798703084878553) (176154980837567966018976392793609331401645957997623272372518817428008999085422503405403146490150133307827637067625381252790470322116580939399275374182400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (176154980837567966018976392793609331401645957997623272372518817428008999085422503405403146490150133307827637067625381252790470322116580939399275374182400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (88077490418783983009488196396804665700822978998811636186259408714004499542711251702701573245075066653913818533812690626395235161058290469699637687091200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (718509349980415676125092605165421144735896420278404848578638302432479079539307141294534127423560253108481799916907320848789095827215802798703084878553 : Int) * (88077490418783983009488196396804665700822978998811636186259408714004499542711251702701573245075066653913818533812690626395235161058290469699637687091200000000000 : Int) = (718509349980415676125092605165421144735896420278404848578638302432479079539307141294534127423560253108481799916907320848789095827215802798703084878553 : Int) * 1 * 176154980837567966018976392793609331401645957997623272372518817428008999085422503405403146490150133307827637067625381252790470322116580939399275374182400000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogP6) / ((1 : Rat) - (q11EdgeS005G024082P01LogY ^ 2)))) = N3.frac (718509349980415676125092605165421144735896420278404848578638302432479079539307141294534127423560253108481799916907320848789095827215802798703084878553) (88077490418783983009488196396804665700822978998811636186259408714004499542711251702701573245075066653913818533812690626395235161058290469699637687091200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G024082P01LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G024082P01LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G024082P01LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G024082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((718173572445 : Int) * 1099511627776 - (1436347144889 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G024082P01LogUp - q11EdgeS005G024082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1436347144889 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1436347144889 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1436347144889 : Int) = (1 : Int) * 1099511627776 * (1436347144889 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G024082P01LogUp - q11EdgeS005G024082P01LogDown) / q11EdgeS005G024082P01LogDown) = N3.frac (1) (1436347144889) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (715723314730651076854165088513736411599751642645707431234774524912072042611790319306997737335764303723261499529178055571211886855615234375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (88077490418783983009488196396804665700822978998811636186259408714004499542711251702701573245075066653913818533812690626395235161058290469699637687091200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6781966762246366691730591122553959258963369382908495986341974470978346464788766381108021139870780132351364027103577178232433107401488366166872101906022400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((191267808210062965753665167255844714125104724397976612942303317946376237090297135312775319107603186481940066732868470332163240964011430056 : Int) * 88077490418783983009488196396804665700822978998811636186259408714004499542711251702701573245075066653913818533812690626395235161058290469699637687091200000000000 - (718509349980415676125092605165421144735896420278404848578638302432479079539307141294534127423560253108481799916907320848789095827215802798703084878553 : Int) * 715723314730651076854165088513736411599751642645707431234774524912072042611790319306997737335764303723261499529178055571211886855615234375) * (6781966762246366691730591122553959258963369382908495986341974470978346464788766381108021139870780132351364027103577178232433107401488366166872101906022400000000000 : Int) = (1812392989345230866203146382813798252355554789068602892750116350199349783060187244884391135128291263248651586387082783765525854348464649141924954324410945566657723 : Int) * 715723314730651076854165088513736411599751642645707431234774524912072042611790319306997737335764303723261499529178055571211886855615234375 * 88077490418783983009488196396804665700822978998811636186259408714004499542711251702701573245075066653913818533812690626395235161058290469699637687091200000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogP6) / ((1 : Rat) - (q11EdgeS005G024082P01LogY ^ 2))))) = N3.frac (1812392989345230866203146382813798252355554789068602892750116350199349783060187244884391135128291263248651586387082783765525854348464649141924954324410945566657723) (6781966762246366691730591122553959258963369382908495986341974470978346464788766381108021139870780132351364027103577178232433107401488366166872101906022400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G024082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6781966762246366691730591122553959258963369382908495986341974470978346464788766381108021139870780132351364027103577178232433107401488366166872101906022400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (66230144162562174723931553931191008388314154129965781116620844443147914695202796690508018944050587229993789327183370881176104564467659825848360370176000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1812392989345230866203146382813798252355554789068602892750116350199349783060187244884391135128291263248651586387082783765525854348464649141924954324410945566657723 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 6781966762246366691730591122553959258963369382908495986341974470978346464788766381108021139870780132351364027103577178232433107401488366166872101906022400000000000) * (66230144162562174723931553931191008388314154129965781116620844443147914695202796690508018944050587229993789327183370881176104564467659825848360370176000000000000000000000 : Int) = (-28208087407784171372699957143211795643010889625527062082662766365669442452970141994761633072593481999388205038083367453999117187358566702308237125775953005206777512945693 : Int) * 6781966762246366691730591122553959258963369382908495986341974470978346464788766381108021139870780132351364027103577178232433107401488366166872101906022400000000000 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogP6) / ((1 : Rat) - (q11EdgeS005G024082P01LogY ^ 2))))) + ((q11EdgeS005G024082P01LogK : Rat) * L2.hi)) = N3.frac (-28208087407784171372699957143211795643010889625527062082662766365669442452970141994761633072593481999388205038083367453999117187358566702308237125775953005206777512945693) (66230144162562174723931553931191008388314154129965781116620844443147914695202796690508018944050587229993789327183370881176104564467659825848360370176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (715723314730651076854165088513736411599751642645707431234774524912072042611790319306997737335764303723261499529178055571211886855615234375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (88077490418783983009488196396804665700822978998811636186259408714004499542711251702701573245075066653913818533812690626395235161058290469699637687091200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1356393352449273338346118224510791851792673876581699197268394894195669292957753276221604227974156026470272805420715435646486621480297673233374420381204480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((191267808210062965753665167255844714125104724397976612942303317946376237090297135312775319107603186481940066732868470332163240964011430056 : Int) * 88077490418783983009488196396804665700822978998811636186259408714004499542711251702701573245075066653913818533812690626395235161058290469699637687091200000000000 + (718509349980415676125092605165421144735896420278404848578638302432479079539307141294534127423560253108481799916907320848789095827215802798703084878553 : Int) * 715723314730651076854165088513736411599751642645707431234774524912072042611790319306997737335764303723261499529178055571211886855615234375) * (1356393352449273338346118224510791851792673876581699197268394894195669292957753276221604227974156026470272805420715435646486621480297673233374420381204480000000000 : Int) = (362478597891176261220026079387412502710205929071586188294598139376092016326957804626688886977529903774375973073157796190545916351835633979863237591082244127590977 : Int) * 715723314730651076854165088513736411599751642645707431234774524912072042611790319306997737335764303723261499529178055571211886855615234375 * 88077490418783983009488196396804665700822978998811636186259408714004499542711251702701573245075066653913818533812690626395235161058290469699637687091200000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogP6) / ((1 : Rat) - (q11EdgeS005G024082P01LogY ^ 2))))) = N3.frac (362478597891176261220026079387412502710205929071586188294598139376092016326957804626688886977529903774375973073157796190545916351835633979863237591082244127590977) (1356393352449273338346118224510791851792673876581699197268394894195669292957753276221604227974156026470272805420715435646486621480297673233374420381204480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1356393352449273338346118224510791851792673876581699197268394894195669292957753276221604227974156026470272805420715435646486621480297673233374420381204480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1436347144889 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1356393352449273338346118224510791851792673876581699197268394894195669292957753276221604227974156026470272805420715435646486621480297673233374420381204480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((362478597891176261220026079387412502710205929071586188294598139376092016326957804626688886977529903774375973073157796190545916351835633979863237591082244127590977 : Int) * 1436347144889 + (1 : Int) * 1356393352449273338346118224510791851792673876581699197268394894195669292957753276221604227974156026470272805420715435646486621480297673233374420381204480000000000) * (1356393352449273338346118224510791851792673876581699197268394894195669292957753276221604227974156026470272805420715435646486621480297673233374420381204480000000000 : Int) = (362478597892120596548206158416827155110810532402530801162761393340463224155160695900502971947646906833310687192015202401085561017621764100505179004642564127590977 : Int) * 1356393352449273338346118224510791851792673876581699197268394894195669292957753276221604227974156026470272805420715435646486621480297673233374420381204480000000000 * 1436347144889 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogP6) / ((1 : Rat) - (q11EdgeS005G024082P01LogY ^ 2))))) + ((q11EdgeS005G024082P01LogUp - q11EdgeS005G024082P01LogDown) / q11EdgeS005G024082P01LogDown)) = N3.frac (362478597892120596548206158416827155110810532402530801162761393340463224155160695900502971947646906833310687192015202401085561017621764100505179004642564127590977) (1356393352449273338346118224510791851792673876581699197268394894195669292957753276221604227974156026470272805420715435646486621480297673233374420381204480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G024082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1356393352449273338346118224510791851792673876581699197268394894195669292957753276221604227974156026470272805420715435646486621480297673233374420381204480000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (66230144162562174723931553931191008388314154129965781116620844443147914695202796690508018944050587229993789327183370881176104564467659825848360370176000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((362478597892120596548206158416827155110810532402530801162761393340463224155160695900502971947646906833310687192015202401085561017621764100505179004642564127590977 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 1356393352449273338346118224510791851792673876581699197268394894195669292957753276221604227974156026470272805420715435646486621480297673233374420381204480000000000) * (66230144162562174723931553931191008388314154129965781116620844443147914695202796690508018944050587229993789327183370881176104564467659825848360370176000000000000000000000 : Int) = (-28208087406657490547068449564768593593301627281126621923261848534752696030099456359125870659754301947640061769403054872238830910339545720483692459699748284137792804919267 : Int) * 1356393352449273338346118224510791851792673876581699197268394894195669292957753276221604227974156026470272805420715435646486621480297673233374420381204480000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogP6) / ((1 : Rat) - (q11EdgeS005G024082P01LogY ^ 2))))) + ((q11EdgeS005G024082P01LogUp - q11EdgeS005G024082P01LogDown) / q11EdgeS005G024082P01LogDown)) + ((q11EdgeS005G024082P01LogK : Rat) * L2.lo)) = N3.frac (-28208087406657490547068449564768593593301627281126621923261848534752696030099456359125870659754301947640061769403054872238830910339545720483692459699748284137792804919267) (66230144162562174723931553931191008388314154129965781116620844443147914695202796690508018944050587229993789327183370881176104564467659825848360370176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (66230144162562174723931553931191008388314154129965781116620844443147914695202796690508018944050587229993789327183370881176104564467659825848360370176000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-468293108740 : Int) * 66230144162562174723931553931191008388314154129965781116620844443147914695202796690508018944050587229993789327183370881176104564467659825848360370176000000000000000000000 ≤ (-28208087407784171372699957143211795643010889625527062082662766365669442452970141994761633072593481999388205038083367453999117187358566702308237125775953005206777512945693 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-28208087407784171372699957143211795643010889625527062082662766365669442452970141994761633072593481999388205038083367453999117187358566702308237125775953005206777512945693 : Int) * 1099511627776 < ((-468293108740 : Int)+1) * 66230144162562174723931553931191008388314154129965781116620844443147914695202796690508018944050587229993789327183370881176104564467659825848360370176000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogP6) / ((1 : Rat) - (q11EdgeS005G024082P01LogY ^ 2))))) + ((q11EdgeS005G024082P01LogK : Rat) * L2.hi))) = N3.frac (-468293108740) 1099511627776 := root129_rdn_cert (-468293108740 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (66230144162562174723931553931191008388314154129965781116620844443147914695202796690508018944050587229993789327183370881176104564467659825848360370176000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-468293108721 : Int)-1) * 66230144162562174723931553931191008388314154129965781116620844443147914695202796690508018944050587229993789327183370881176104564467659825848360370176000000000000000000000 < (-28208087406657490547068449564768593593301627281126621923261848534752696030099456359125870659754301947640061769403054872238830910339545720483692459699748284137792804919267 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-28208087406657490547068449564768593593301627281126621923261848534752696030099456359125870659754301947640061769403054872238830910339545720483692459699748284137792804919267 : Int) * 1099511627776 ≤ (-468293108721 : Int) * 66230144162562174723931553931191008388314154129965781116620844443147914695202796690508018944050587229993789327183370881176104564467659825848360370176000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogP6) / ((1 : Rat) - (q11EdgeS005G024082P01LogY ^ 2))))) + ((q11EdgeS005G024082P01LogUp - q11EdgeS005G024082P01LogDown) / q11EdgeS005G024082P01LogDown)) + ((q11EdgeS005G024082P01LogK : Rat) * L2.lo))) = N3.frac (-468293108721) 1099511627776 := root129_rup_cert (-468293108721 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G024082P01LogPositive.lo = N3.frac (-117073277185) (274877906944) := by simp only [q11EdgeS005G024082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G024082P01LogPositive.hi = N3.frac (-468293108721) (1099511627776) := by simp only [q11EdgeS005G024082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-468293108740 : Int) * 274877906944 = (-117073277185 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogP6) / ((1 : Rat) - (q11EdgeS005G024082P01LogY ^ 2))))) + ((q11EdgeS005G024082P01LogK : Rat) * L2.hi))) = q11EdgeS005G024082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-468293108721 : Int) * 1099511627776 = (-468293108721 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P01LogY * q11EdgeS005G024082P01LogP6) / ((1 : Rat) - (q11EdgeS005G024082P01LogY ^ 2))))) + ((q11EdgeS005G024082P01LogUp - q11EdgeS005G024082P01LogDown) / q11EdgeS005G024082P01LogDown)) + ((q11EdgeS005G024082P01LogK : Rat) * L2.lo))) = q11EdgeS005G024082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G024082P01LogValue : QI := ⟨((-117073277185 : Rat) / 274877906944), ((-468293108721 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G024082P01LogValue_exact : logI q11EdgeS005G024082P01LogArgument = q11EdgeS005G024082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G024082P01LogArgument q11EdgeS005G024082P01LogK q11EdgeS005G024082P01LogPositive q11EdgeS005G024082P01LogValue q11EdgeS005G024082P01LogK_exact q11EdgeS005G024082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P01LogArgument = N3.frac (214748120378218768010303660164096284245765009) (328775750679687367684749675618066088506250000) := by simp only [q11EdgeS005G024082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (328775750679687367684749675618066088506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 328775750679687367684749675618066088506250000 < (214748120378218768010303660164096284245765009 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G024082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P01LogPositive.lo = N3.frac (-117073277185) (274877906944) := by simp only [q11EdgeS005G024082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G024082P01LogPositive.hi = N3.frac (-468293108721) (1099511627776) := by simp only [q11EdgeS005G024082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G024082P01LogValue.lo = N3.frac (-117073277185) (274877906944) := by simp only [q11EdgeS005G024082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G024082P01LogValue.hi = N3.frac (-468293108721) (1099511627776) := by simp only [q11EdgeS005G024082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-117073277185 : Int) * 274877906944 = (-117073277185 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082P01LogPositive.lo = q11EdgeS005G024082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-468293108721 : Int) * 1099511627776 = (-468293108721 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G024082P01LogPositive.hi = q11EdgeS005G024082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G024082P01AtanMagnitude : Rat := ((3131518026852705283753 : Rat) / 14315785525975000000000)
def q11EdgeS005G024082P01AtanReduced : Rat := ((3131518026852705283753 : Rat) / 14315785525975000000000)
def q11EdgeS005G024082P01AtanRatio : Rat := ((-1789713418564178864988 : Rat) / 60394660130752705283753)
def q11EdgeS005G024082P01AtanDown : Rat := ((-32582528155 : Rat) / 1099511627776)
def q11EdgeS005G024082P01AtanUp : Rat := ((-16291264077 : Rat) / 549755813888)
def q11EdgeS005G024082P01AtanIndex : Nat := 1
theorem q11EdgeS005G024082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G024082P01AtanArgument = q11EdgeS005G024082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G024082P01AtanArgument = N3.frac (-3131518026852705283753) (14315785525975000000000) := by simp only [q11EdgeS005G024082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (14315785525975000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-3131518026852705283753 : Int) * 1 < (0 : Int) * 14315785525975000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G024082P01AtanArgument) = N3.frac (3131518026852705283753) (14315785525975000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-3131518026852705283753) (14315785525975000000000))
  have hBridge8 : q11EdgeS005G024082P01AtanMagnitude = N3.frac (3131518026852705283753) (14315785525975000000000) := by simp only [q11EdgeS005G024082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3131518026852705283753 : Int) * 14315785525975000000000 = (3131518026852705283753 : Int) * 14315785525975000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G024082P01AtanArgument) = q11EdgeS005G024082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G024082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082P01AtanMagnitude = q11EdgeS005G024082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G024082P01AtanMagnitude = N3.frac (3131518026852705283753) (14315785525975000000000) := by simp only [q11EdgeS005G024082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (14315785525975000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (3131518026852705283753 : Int) * 1 ≤ (1 : Int) * 14315785525975000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G024082P01AtanReduced = N3.frac (3131518026852705283753) (14315785525975000000000) := by simp only [q11EdgeS005G024082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3131518026852705283753 : Int) * 14315785525975000000000 = (3131518026852705283753 : Int) * 14315785525975000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082P01AtanMagnitude = q11EdgeS005G024082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G024082P01AtanIndex_exact : atIdx q11EdgeS005G024082P01AtanReduced = q11EdgeS005G024082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G024082P01AtanReduced = N3.frac (3131518026852705283753) (14315785525975000000000) := by simp only [q11EdgeS005G024082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (14315785525975000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 14315785525975000000000 ≤ (3131518026852705283753 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14315785525975000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (3131518026852705283753 : Int) * 8 < (3 : Int) * 14315785525975000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G024082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G024082P01AtanIndex]
theorem q11EdgeS005G024082P01AtanRatio_exact : (q11EdgeS005G024082P01AtanReduced - (q11EdgeS005G024082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082P01AtanReduced * ((q11EdgeS005G024082P01AtanIndex : Rat) / 4)) = q11EdgeS005G024082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G024082P01AtanReduced = N3.frac (3131518026852705283753) (14315785525975000000000) := by simp only [q11EdgeS005G024082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G024082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G024082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G024082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G024082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3131518026852705283753 : Int) * 4 - (1 : Int) * 14315785525975000000000) * (14315785525975000000000 : Int) = (-447428354641044716247 : Int) * 14315785525975000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082P01AtanReduced - ((q11EdgeS005G024082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-447428354641044716247) (14315785525975000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (57263142103900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3131518026852705283753 : Int) * (1 : Int) * (57263142103900000000000 : Int) = (3131518026852705283753 : Int) * 14315785525975000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P01AtanReduced * ((q11EdgeS005G024082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (3131518026852705283753) (57263142103900000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57263142103900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57263142103900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 57263142103900000000000 + (3131518026852705283753 : Int) * 1) * (57263142103900000000000 : Int) = (60394660130752705283753 : Int) * 1 * 57263142103900000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G024082P01AtanReduced * ((q11EdgeS005G024082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (60394660130752705283753) (57263142103900000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (57263142103900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (60394660130752705283753 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (60394660130752705283753 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-447428354641044716247 : Int) * 57263142103900000000000 * (60394660130752705283753 : Int) = (-1789713418564178864988 : Int) * 14315785525975000000000 * (60394660130752705283753 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G024082P01AtanReduced - ((q11EdgeS005G024082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P01AtanReduced * ((q11EdgeS005G024082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1789713418564178864988) (60394660130752705283753) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G024082P01AtanRatio = N3.frac (-1789713418564178864988) (60394660130752705283753) := by simp only [q11EdgeS005G024082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (60394660130752705283753 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (60394660130752705283753 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1789713418564178864988 : Int) * 60394660130752705283753 = (-1789713418564178864988 : Int) * 60394660130752705283753 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082P01AtanReduced - ((q11EdgeS005G024082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P01AtanReduced * ((q11EdgeS005G024082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082P01AtanDown_exact : rdn q11EdgeS005G024082P01AtanRatio = q11EdgeS005G024082P01AtanDown := by
  have hBridge1 : q11EdgeS005G024082P01AtanRatio = N3.frac (-1789713418564178864988) (60394660130752705283753) := by simp only [q11EdgeS005G024082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (60394660130752705283753 : Nat) := by decide +kernel
  have hInt3 : (-32582528155 : Int) * 60394660130752705283753 ≤ (-1789713418564178864988 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1789713418564178864988 : Int) * 1099511627776 < ((-32582528155 : Int)+1) * 60394660130752705283753 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G024082P01AtanRatio) = N3.frac (-32582528155) 1099511627776 := root129_rdn_cert (-32582528155 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P01AtanDown = N3.frac (-32582528155) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-32582528155 : Int) * 1099511627776 = (-32582528155 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G024082P01AtanRatio) = q11EdgeS005G024082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G024082P01AtanUp_exact : rup q11EdgeS005G024082P01AtanRatio = q11EdgeS005G024082P01AtanUp := by
  have hBridge1 : q11EdgeS005G024082P01AtanRatio = N3.frac (-1789713418564178864988) (60394660130752705283753) := by simp only [q11EdgeS005G024082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (60394660130752705283753 : Nat) := by decide +kernel
  have hInt3 : ((-32582528154 : Int)-1) * 60394660130752705283753 < (-1789713418564178864988 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1789713418564178864988 : Int) * 1099511627776 ≤ (-32582528154 : Int) * 60394660130752705283753 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G024082P01AtanRatio) = N3.frac (-32582528154) 1099511627776 := root129_rup_cert (-32582528154 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P01AtanUp = N3.frac (-16291264077) (549755813888) := by simp only [q11EdgeS005G024082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-32582528154 : Int) * 549755813888 = (-16291264077 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G024082P01AtanRatio) = q11EdgeS005G024082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G024082P01AtanH0 : Rat := ((1788975623658631692482157168550244293653244625708829650035782441475557813730321039101525044945397501843147566482235562940793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G024082P01AtanH1 : Rat := ((493153193159781147936262553325387843895254952397674974861514530533519109737574141458727417274340191 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G024082P01AtanH2 : Rat := ((1223657517367056285050554826094523247128576517766782540926752070778055374893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G024082P01AtanH3 : Rat := ((144589909666230932021944749094073754155884115397199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G024082P01AtanH4 : Rat := ((13288629425492178612431711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G024082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P01AtanP1 : Rat := ((1061621140971367704025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G024082P01AtanP2 : Rat := ((1127039446957348579555961393422800001200625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G024082P01AtanP3 : Rat := ((1196488903598599650342145890106370711997253854465518349645015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G024082P01AtanP4 : Rat := ((1270217914997926142379791612459058055497351595385354679758312135956498501441500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G024082P01AtanP5 : Rat := ((1348490192202370108611994814141206844355589475356462423106997014637093730921974884629341199792546884765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G024082P01AtanP6 : Rat := ((1431585696434579087306436962828399413268134158744234023338473735035259929928803284075969572073848811699156519074451406494140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G024082P01AtanH6_exact : hsum (-q11EdgeS005G024082P01AtanDown ^ 2) 6 0 = q11EdgeS005G024082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G024082P01AtanDown = N3.frac (-32582528155) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32582528155 : Int) * (-32582528155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061621140971367704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P01AtanDown ^ 2) = (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) := pow_two q11EdgeS005G024082P01AtanDown
  have hBridge8 : (q11EdgeS005G024082P01AtanDown ^ 2) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P01AtanDown ^ 2)) = N3.frac (-1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G024082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G024082P01AtanH5_exact : hsum (-q11EdgeS005G024082P01AtanDown ^ 2) 5 1 = q11EdgeS005G024082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G024082P01AtanDown = N3.frac (-32582528155) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32582528155 : Int) * (-32582528155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061621140971367704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P01AtanDown ^ 2) = (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) := pow_two q11EdgeS005G024082P01AtanDown
  have hBridge8 : (q11EdgeS005G024082P01AtanDown ^ 2) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P01AtanDown ^ 2)) = N3.frac (-1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1061621140971367704025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH6)) = q11EdgeS005G024082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P01AtanDown ^ 2) 5 0 q11EdgeS005G024082P01AtanH6 q11EdgeS005G024082P01AtanH5 q11EdgeS005G024082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a5304a7a2b621358 : q11EdgeS005G024082P01AtanH4 = N3.frac (13288629425492178612431711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P01AtanH4_exact : hsum (-q11EdgeS005G024082P01AtanDown ^ 2) 4 2 = q11EdgeS005G024082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G024082P01AtanDown = N3.frac (-32582528155) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32582528155 : Int) * (-32582528155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061621140971367704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P01AtanDown ^ 2) = (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) := pow_two q11EdgeS005G024082P01AtanDown
  have hBridge8 : (q11EdgeS005G024082P01AtanDown ^ 2) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P01AtanDown ^ 2)) = N3.frac (-1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P01AtanH4 = N3.frac (13288629425492178612431711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a5304a7a2b621358
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1061621140971367704025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1061621140971367704025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH5) = N3.frac (-1061621140971367704025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1061621140971367704025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288629425492178612431711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH5)) = N3.frac (13288629425492178612431711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288629425492178612431711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288629425492178612431711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH5)) = q11EdgeS005G024082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P01AtanDown ^ 2) 4 1 q11EdgeS005G024082P01AtanH5 q11EdgeS005G024082P01AtanH4 q11EdgeS005G024082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c0a42f7bb88c07d6 : q11EdgeS005G024082P01AtanH3 = N3.frac (144589909666230932021944749094073754155884115397199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P01AtanH3_exact : hsum (-q11EdgeS005G024082P01AtanDown ^ 2) 3 3 = q11EdgeS005G024082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G024082P01AtanDown = N3.frac (-32582528155) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32582528155 : Int) * (-32582528155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061621140971367704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P01AtanDown ^ 2) = (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) := pow_two q11EdgeS005G024082P01AtanDown
  have hBridge8 : (q11EdgeS005G024082P01AtanDown ^ 2) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P01AtanDown ^ 2)) = N3.frac (-1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P01AtanH3 = N3.frac (144589909666230932021944749094073754155884115397199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0a42f7bb88c07d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P01AtanH4 = N3.frac (13288629425492178612431711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a5304a7a2b621358
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1061621140971367704025 : Int) * (13288629425492178612431711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-14107489932636697174292763548323541436172336775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH4) = N3.frac (-14107489932636697174292763548323541436172336775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-14107489932636697174292763548323541436172336775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144589909666230932021944749094073754155884115397199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH4)) = N3.frac (144589909666230932021944749094073754155884115397199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144589909666230932021944749094073754155884115397199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144589909666230932021944749094073754155884115397199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH4)) = q11EdgeS005G024082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P01AtanDown ^ 2) 3 2 q11EdgeS005G024082P01AtanH4 q11EdgeS005G024082P01AtanH3 q11EdgeS005G024082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_11da586956369c29 : q11EdgeS005G024082P01AtanH2 = N3.frac (1223657517367056285050554826094523247128576517766782540926752070778055374893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P01AtanH2_exact : hsum (-q11EdgeS005G024082P01AtanDown ^ 2) 2 4 = q11EdgeS005G024082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G024082P01AtanDown = N3.frac (-32582528155) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32582528155 : Int) * (-32582528155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061621140971367704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P01AtanDown ^ 2) = (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) := pow_two q11EdgeS005G024082P01AtanDown
  have hBridge8 : (q11EdgeS005G024082P01AtanDown ^ 2) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P01AtanDown ^ 2)) = N3.frac (-1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P01AtanH2 = N3.frac (1223657517367056285050554826094523247128576517766782540926752070778055374893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_11da586956369c29
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P01AtanH3 = N3.frac (144589909666230932021944749094073754155884115397199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c0a42f7bb88c07d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1061621140971367704025 : Int) * (144589909666230932021944749094073754155884115397199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-153499704872811070134068384063856867973964553604279410304205343546025975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH3) = N3.frac (-153499704872811070134068384063856867973964553604279410304205343546025975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-153499704872811070134068384063856867973964553604279410304205343546025975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223657517367056285050554826094523247128576517766782540926752070778055374893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH3)) = N3.frac (1223657517367056285050554826094523247128576517766782540926752070778055374893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223657517367056285050554826094523247128576517766782540926752070778055374893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223657517367056285050554826094523247128576517766782540926752070778055374893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH3)) = q11EdgeS005G024082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P01AtanDown ^ 2) 2 3 q11EdgeS005G024082P01AtanH3 q11EdgeS005G024082P01AtanH2 q11EdgeS005G024082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_153a96ef5d2289c2 : q11EdgeS005G024082P01AtanH1 = N3.frac (493153193159781147936262553325387843895254952397674974861514530533519109737574141458727417274340191) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P01AtanH1_exact : hsum (-q11EdgeS005G024082P01AtanDown ^ 2) 1 5 = q11EdgeS005G024082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G024082P01AtanDown = N3.frac (-32582528155) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32582528155 : Int) * (-32582528155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061621140971367704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P01AtanDown ^ 2) = (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) := pow_two q11EdgeS005G024082P01AtanDown
  have hBridge8 : (q11EdgeS005G024082P01AtanDown ^ 2) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P01AtanDown ^ 2)) = N3.frac (-1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P01AtanH1 = N3.frac (493153193159781147936262553325387843895254952397674974861514530533519109737574141458727417274340191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_153a96ef5d2289c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P01AtanH2 = N3.frac (1223657517367056285050554826094523247128576517766782540926752070778055374893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_11da586956369c29
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1061621140971367704025 : Int) * (1223657517367056285050554826094523247128576517766782540926752070778055374893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-259812137949081096987460799778694577969792266711814996252080873413646917753825596576824808008865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH2) = N3.frac (-259812137949081096987460799778694577969792266711814996252080873413646917753825596576824808008865) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-259812137949081096987460799778694577969792266711814996252080873413646917753825596576824808008865 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493153193159781147936262553325387843895254952397674974861514530533519109737574141458727417274340191 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH2)) = N3.frac (493153193159781147936262553325387843895254952397674974861514530533519109737574141458727417274340191) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493153193159781147936262553325387843895254952397674974861514530533519109737574141458727417274340191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493153193159781147936262553325387843895254952397674974861514530533519109737574141458727417274340191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH2)) = q11EdgeS005G024082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P01AtanDown ^ 2) 1 4 q11EdgeS005G024082P01AtanH2 q11EdgeS005G024082P01AtanH1 q11EdgeS005G024082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_445b863665c414e5 : q11EdgeS005G024082P01AtanH0 = N3.frac (1788975623658631692482157168550244293653244625708829650035782441475557813730321039101525044945397501843147566482235562940793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P01AtanH0_exact : hsum (-q11EdgeS005G024082P01AtanDown ^ 2) 0 6 = q11EdgeS005G024082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G024082P01AtanDown = N3.frac (-32582528155) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32582528155 : Int) * (-32582528155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061621140971367704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P01AtanDown ^ 2) = (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) := pow_two q11EdgeS005G024082P01AtanDown
  have hBridge8 : (q11EdgeS005G024082P01AtanDown ^ 2) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P01AtanDown ^ 2)) = N3.frac (-1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P01AtanH0 = N3.frac (1788975623658631692482157168550244293653244625708829650035782441475557813730321039101525044945397501843147566482235562940793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_445b863665c414e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P01AtanH1 = N3.frac (493153193159781147936262553325387843895254952397674974861514530533519109737574141458727417274340191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_153a96ef5d2289c2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1061621140971367704025 : Int) * (493153193159781147936262553325387843895254952397674974861514530533519109737574141458727417274340191 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-523541855595960149394817647842935257241488721822244355864492607110988327349908776819184877738015341933331694878449968775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH1) = N3.frac (-523541855595960149394817647842935257241488721822244355864492607110988327349908776819184877738015341933331694878449968775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-523541855595960149394817647842935257241488721822244355864492607110988327349908776819184877738015341933331694878449968775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788975623658631692482157168550244293653244625708829650035782441475557813730321039101525044945397501843147566482235562940793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH1)) = N3.frac (1788975623658631692482157168550244293653244625708829650035782441475557813730321039101525044945397501843147566482235562940793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788975623658631692482157168550244293653244625708829650035782441475557813730321039101525044945397501843147566482235562940793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788975623658631692482157168550244293653244625708829650035782441475557813730321039101525044945397501843147566482235562940793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P01AtanDown ^ 2)) * q11EdgeS005G024082P01AtanH1)) = q11EdgeS005G024082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P01AtanDown ^ 2) 0 5 q11EdgeS005G024082P01AtanH1 q11EdgeS005G024082P01AtanH0 q11EdgeS005G024082P01AtanH1_exact hBridge33
theorem q11EdgeS005G024082P01AtanP0_exact : (q11EdgeS005G024082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G024082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_606ef4eec6efa1bc : q11EdgeS005G024082P01AtanP1 = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P01AtanP1_exact : (q11EdgeS005G024082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G024082P01AtanP1 = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_606ef4eec6efa1bc
  have hBridge2 : q11EdgeS005G024082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P01AtanDown = N3.frac (-32582528155) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32582528155 : Int) * (-32582528155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061621140971367704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P01AtanDown ^ 2) = (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) := pow_two q11EdgeS005G024082P01AtanDown
  have hBridge10 : (q11EdgeS005G024082P01AtanDown ^ 2) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1061621140971367704025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061621140971367704025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P01AtanP0 * (q11EdgeS005G024082P01AtanDown ^ 2)) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1061621140971367704025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1061621140971367704025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P01AtanP0 * (q11EdgeS005G024082P01AtanDown ^ 2)) = q11EdgeS005G024082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P01AtanDown ^ 2) 0 q11EdgeS005G024082P01AtanP0 q11EdgeS005G024082P01AtanP1 q11EdgeS005G024082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b9eaaab4a798043d : q11EdgeS005G024082P01AtanP2 = N3.frac (1127039446957348579555961393422800001200625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P01AtanP2_exact : (q11EdgeS005G024082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G024082P01AtanP2 = N3.frac (1127039446957348579555961393422800001200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9eaaab4a798043d
  have hBridge2 : q11EdgeS005G024082P01AtanP1 = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_606ef4eec6efa1bc
  have hBridge3 : q11EdgeS005G024082P01AtanDown = N3.frac (-32582528155) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32582528155 : Int) * (-32582528155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061621140971367704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P01AtanDown ^ 2) = (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) := pow_two q11EdgeS005G024082P01AtanDown
  have hBridge10 : (q11EdgeS005G024082P01AtanDown ^ 2) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1061621140971367704025 : Int) * (1061621140971367704025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1127039446957348579555961393422800001200625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P01AtanP1 * (q11EdgeS005G024082P01AtanDown ^ 2)) = N3.frac (1127039446957348579555961393422800001200625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1127039446957348579555961393422800001200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1127039446957348579555961393422800001200625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P01AtanP1 * (q11EdgeS005G024082P01AtanDown ^ 2)) = q11EdgeS005G024082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P01AtanDown ^ 2) 1 q11EdgeS005G024082P01AtanP1 q11EdgeS005G024082P01AtanP2 q11EdgeS005G024082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f9f72432b5c398b4 : q11EdgeS005G024082P01AtanP3 = N3.frac (1196488903598599650342145890106370711997253854465518349645015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P01AtanP3_exact : (q11EdgeS005G024082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G024082P01AtanP3 = N3.frac (1196488903598599650342145890106370711997253854465518349645015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f9f72432b5c398b4
  have hBridge2 : q11EdgeS005G024082P01AtanP2 = N3.frac (1127039446957348579555961393422800001200625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9eaaab4a798043d
  have hBridge3 : q11EdgeS005G024082P01AtanDown = N3.frac (-32582528155) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32582528155 : Int) * (-32582528155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061621140971367704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P01AtanDown ^ 2) = (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) := pow_two q11EdgeS005G024082P01AtanDown
  have hBridge10 : (q11EdgeS005G024082P01AtanDown ^ 2) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1127039446957348579555961393422800001200625 : Int) * (1061621140971367704025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1196488903598599650342145890106370711997253854465518349645015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P01AtanP2 * (q11EdgeS005G024082P01AtanDown ^ 2)) = N3.frac (1196488903598599650342145890106370711997253854465518349645015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1196488903598599650342145890106370711997253854465518349645015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1196488903598599650342145890106370711997253854465518349645015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P01AtanP2 * (q11EdgeS005G024082P01AtanDown ^ 2)) = q11EdgeS005G024082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P01AtanDown ^ 2) 2 q11EdgeS005G024082P01AtanP2 q11EdgeS005G024082P01AtanP3 q11EdgeS005G024082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7be08554cb1e227e : q11EdgeS005G024082P01AtanP4 = N3.frac (1270217914997926142379791612459058055497351595385354679758312135956498501441500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P01AtanP4_exact : (q11EdgeS005G024082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G024082P01AtanP4 = N3.frac (1270217914997926142379791612459058055497351595385354679758312135956498501441500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7be08554cb1e227e
  have hBridge2 : q11EdgeS005G024082P01AtanP3 = N3.frac (1196488903598599650342145890106370711997253854465518349645015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f9f72432b5c398b4
  have hBridge3 : q11EdgeS005G024082P01AtanDown = N3.frac (-32582528155) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32582528155 : Int) * (-32582528155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061621140971367704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P01AtanDown ^ 2) = (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) := pow_two q11EdgeS005G024082P01AtanDown
  have hBridge10 : (q11EdgeS005G024082P01AtanDown ^ 2) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1196488903598599650342145890106370711997253854465518349645015625 : Int) * (1061621140971367704025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1270217914997926142379791612459058055497351595385354679758312135956498501441500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P01AtanP3 * (q11EdgeS005G024082P01AtanDown ^ 2)) = N3.frac (1270217914997926142379791612459058055497351595385354679758312135956498501441500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1270217914997926142379791612459058055497351595385354679758312135956498501441500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1270217914997926142379791612459058055497351595385354679758312135956498501441500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P01AtanP3 * (q11EdgeS005G024082P01AtanDown ^ 2)) = q11EdgeS005G024082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P01AtanDown ^ 2) 3 q11EdgeS005G024082P01AtanP3 q11EdgeS005G024082P01AtanP4 q11EdgeS005G024082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eaffada1afa89a00 : q11EdgeS005G024082P01AtanP5 = N3.frac (1348490192202370108611994814141206844355589475356462423106997014637093730921974884629341199792546884765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P01AtanP5_exact : (q11EdgeS005G024082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G024082P01AtanP5 = N3.frac (1348490192202370108611994814141206844355589475356462423106997014637093730921974884629341199792546884765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eaffada1afa89a00
  have hBridge2 : q11EdgeS005G024082P01AtanP4 = N3.frac (1270217914997926142379791612459058055497351595385354679758312135956498501441500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7be08554cb1e227e
  have hBridge3 : q11EdgeS005G024082P01AtanDown = N3.frac (-32582528155) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32582528155 : Int) * (-32582528155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061621140971367704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P01AtanDown ^ 2) = (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) := pow_two q11EdgeS005G024082P01AtanDown
  have hBridge10 : (q11EdgeS005G024082P01AtanDown ^ 2) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1270217914997926142379791612459058055497351595385354679758312135956498501441500390625 : Int) * (1061621140971367704025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1348490192202370108611994814141206844355589475356462423106997014637093730921974884629341199792546884765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P01AtanP4 * (q11EdgeS005G024082P01AtanDown ^ 2)) = N3.frac (1348490192202370108611994814141206844355589475356462423106997014637093730921974884629341199792546884765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1348490192202370108611994814141206844355589475356462423106997014637093730921974884629341199792546884765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1348490192202370108611994814141206844355589475356462423106997014637093730921974884629341199792546884765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P01AtanP4 * (q11EdgeS005G024082P01AtanDown ^ 2)) = q11EdgeS005G024082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P01AtanDown ^ 2) 4 q11EdgeS005G024082P01AtanP4 q11EdgeS005G024082P01AtanP5 q11EdgeS005G024082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_15b24374755bef5f : q11EdgeS005G024082P01AtanP6 = N3.frac (1431585696434579087306436962828399413268134158744234023338473735035259929928803284075969572073848811699156519074451406494140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P01AtanP6_exact : (q11EdgeS005G024082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G024082P01AtanP6 = N3.frac (1431585696434579087306436962828399413268134158744234023338473735035259929928803284075969572073848811699156519074451406494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_15b24374755bef5f
  have hBridge2 : q11EdgeS005G024082P01AtanP5 = N3.frac (1348490192202370108611994814141206844355589475356462423106997014637093730921974884629341199792546884765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eaffada1afa89a00
  have hBridge3 : q11EdgeS005G024082P01AtanDown = N3.frac (-32582528155) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32582528155 : Int) * (-32582528155 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1061621140971367704025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P01AtanDown ^ 2) = (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanDown) := pow_two q11EdgeS005G024082P01AtanDown
  have hBridge10 : (q11EdgeS005G024082P01AtanDown ^ 2) = N3.frac (1061621140971367704025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1348490192202370108611994814141206844355589475356462423106997014637093730921974884629341199792546884765625 : Int) * (1061621140971367704025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1431585696434579087306436962828399413268134158744234023338473735035259929928803284075969572073848811699156519074451406494140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P01AtanP5 * (q11EdgeS005G024082P01AtanDown ^ 2)) = N3.frac (1431585696434579087306436962828399413268134158744234023338473735035259929928803284075969572073848811699156519074451406494140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1431585696434579087306436962828399413268134158744234023338473735035259929928803284075969572073848811699156519074451406494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1431585696434579087306436962828399413268134158744234023338473735035259929928803284075969572073848811699156519074451406494140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P01AtanP5 * (q11EdgeS005G024082P01AtanDown ^ 2)) = q11EdgeS005G024082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P01AtanDown ^ 2) 5 q11EdgeS005G024082P01AtanP5 q11EdgeS005G024082P01AtanP6 q11EdgeS005G024082P01AtanP5_exact hBridge19
def q11EdgeS005G024082P01AtanSeries : QI := ⟨((-916077481319693293909588812699025960867887656349115891332852124150113018277825463374604871228114531523715301354946847159274280889424830785520666277397836685895 : Rat) / (9009 * 2 ^ 520)), ((-916077481291569461155142510459629462093038668061259399595060675008863548338622529252388690670127789474893928133714966160889658531681520986947242270437238021561 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G024082P01AtanShifted : QI := ⟨((3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G024082P01AtanPositive : QI := ⟨((3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G024082P01AtanValue : QI := ⟨((-236783892965 : Rat) / 1099511627776), ((-236783892963 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_02667b689d7d4cdd : q11EdgeS005G024082P01AtanSeries.lo = N3.frac (-916077481319693293909588812699025960867887656349115891332852124150113018277825463374604871228114531523715301354946847159274280889424830785520666277397836685895) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_238be391e38f6c0d : q11EdgeS005G024082P01AtanSeries.hi = N3.frac (-916077481291569461155142510459629462093038668061259399595060675008863548338622529252388690670127789474893928133714966160889658531681520986947242270437238021561) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P01AtanSeries_exact : atser q11EdgeS005G024082P01AtanRatio = q11EdgeS005G024082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G024082P01AtanRatio q11EdgeS005G024082P01AtanDown q11EdgeS005G024082P01AtanUp q11EdgeS005G024082P01AtanH0 q11EdgeS005G024082P01AtanP6 q11EdgeS005G024082P01AtanSeries
    q11EdgeS005G024082P01AtanDown_exact q11EdgeS005G024082P01AtanUp_exact q11EdgeS005G024082P01AtanH0_exact q11EdgeS005G024082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P01AtanDown = N3.frac (-32582528155) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P01AtanUp = N3.frac (-16291264077) (549755813888) := by simp only [q11EdgeS005G024082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P01AtanH0 = N3.frac (1788975623658631692482157168550244293653244625708829650035782441475557813730321039101525044945397501843147566482235562940793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_445b863665c414e5
  have hBridge7 : q11EdgeS005G024082P01AtanP6 = N3.frac (1431585696434579087306436962828399413268134158744234023338473735035259929928803284075969572073848811699156519074451406494140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_15b24374755bef5f
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-32582528155 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-32582528155 : Int) * (1788975623658631692482157168550244293653244625708829650035782441475557813730321039101525044945397501843147566482235562940793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-58289348626466051229075187779423415230084930824260378904389678156832002210198430833714295680371054541471019978727174536860662520526915 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanH0) = N3.frac (-58289348626466051229075187779423415230084930824260378904389678156832002210198430833714295680371054541471019978727174536860662520526915) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G024082P01AtanDown) = N3.frac (32582528155) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-32582528155) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (32582528155 : Int) * (1431585696434579087306436962828399413268134158744234023338473735035259929928803284075969572073848811699156519074451406494140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (46644681260374956227736185454089012316394461791601244509334747566514366584648560148861741741019480646401060672495107493274686756591796875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G024082P01AtanDown) * q11EdgeS005G024082P01AtanP6) = N3.frac (46644681260374956227736185454089012316394461791601244509334747566514366584648560148861741741019480646401060672495107493274686756591796875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (46644681260374956227736185454089012316394461791601244509334747566514366584648560148861741741019480646401060672495107493274686756591796875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (46644681260374956227736185454089012316394461791601244509334747566514366584648560148861741741019480646401060672495107493274686756591796875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G024082P01AtanDown) * q11EdgeS005G024082P01AtanP6) / (13 : Rat)) = N3.frac (46644681260374956227736185454089012316394461791601244509334747566514366584648560148861741741019480646401060672495107493274686756591796875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-58289348626466051229075187779423415230084930824260378904389678156832002210198430833714295680371054541471019978727174536860662520526915 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (46644681260374956227736185454089012316394461791601244509334747566514366584648560148861741741019480646401060672495107493274686756591796875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-916077481319693293909588812699025960867887656349115891332852124150113018277825463374604871228114531523715301354946847159274280889424830785520666277397836685895 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanH0) - (((-q11EdgeS005G024082P01AtanDown) * q11EdgeS005G024082P01AtanP6) / (13 : Rat))) = N3.frac (-916077481319693293909588812699025960867887656349115891332852124150113018277825463374604871228114531523715301354946847159274280889424830785520666277397836685895) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-58289348626466051229075187779423415230084930824260378904389678156832002210198430833714295680371054541471019978727174536860662520526915 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (46644681260374956227736185454089012316394461791601244509334747566514366584648560148861741741019480646401060672495107493274686756591796875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-916077481319693293844939284472146271536245303309748520262329400106953693387887503247415959141791627157392927301893846983362410797346611799841950432761606217145 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanH0) + (((-q11EdgeS005G024082P01AtanDown) * q11EdgeS005G024082P01AtanP6) / (13 : Rat))) = N3.frac (-916077481319693293844939284472146271536245303309748520262329400106953693387887503247415959141791627157392927301893846983362410797346611799841950432761606217145) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-16291264077 : Int) * 1099511627776 - (-32582528155 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G024082P01AtanUp - q11EdgeS005G024082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-916077481319693293844939284472146271536245303309748520262329400106953693387887503247415959141791627157392927301893846983362410797346611799841950432761606217145 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-916077481291569461155142510459629462093038668061259399595060675008863548338622529252388690670127789474893928133714966160889658531681520986947242270437238021561 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanH0) + (((-q11EdgeS005G024082P01AtanDown) * q11EdgeS005G024082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P01AtanUp - q11EdgeS005G024082P01AtanDown)) = N3.frac (-916077481291569461155142510459629462093038668061259399595060675008863548338622529252388690670127789474893928133714966160889658531681520986947242270437238021561) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G024082P01AtanSeries.lo = N3.frac (-916077481319693293909588812699025960867887656349115891332852124150113018277825463374604871228114531523715301354946847159274280889424830785520666277397836685895) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02667b689d7d4cdd
  have hBridge53 : q11EdgeS005G024082P01AtanSeries.hi = N3.frac (-916077481291569461155142510459629462093038668061259399595060675008863548338622529252388690670127789474893928133714966160889658531681520986947242270437238021561) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_238be391e38f6c0d
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-916077481319693293909588812699025960867887656349115891332852124150113018277825463374604871228114531523715301354946847159274280889424830785520666277397836685895 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-916077481319693293909588812699025960867887656349115891332852124150113018277825463374604871228114531523715301354946847159274280889424830785520666277397836685895 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanH0) - (((-q11EdgeS005G024082P01AtanDown) * q11EdgeS005G024082P01AtanP6) / (13 : Rat))) = q11EdgeS005G024082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-916077481291569461155142510459629462093038668061259399595060675008863548338622529252388690670127789474893928133714966160889658531681520986947242270437238021561 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-916077481291569461155142510459629462093038668061259399595060675008863548338622529252388690670127789474893928133714966160889658531681520986947242270437238021561 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G024082P01AtanDown * q11EdgeS005G024082P01AtanH0) + (((-q11EdgeS005G024082P01AtanDown) * q11EdgeS005G024082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P01AtanUp - q11EdgeS005G024082P01AtanDown)) = q11EdgeS005G024082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_58144341e9770ea6 : q11EdgeS005G024082P01AtanShifted.lo = N3.frac (3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_381f18a1ef3723a0 : q11EdgeS005G024082P01AtanShifted.hi = N3.frac (3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P01AtanShifted_exact : atanS q11EdgeS005G024082P01AtanReduced = q11EdgeS005G024082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G024082P01AtanReduced q11EdgeS005G024082P01AtanRatio q11EdgeS005G024082P01AtanIndex q11EdgeS005G024082P01AtanSeries q11EdgeS005G024082P01AtanShifted
    q11EdgeS005G024082P01AtanIndex_exact q11EdgeS005G024082P01AtanRatio_exact q11EdgeS005G024082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P01AtanSeries.lo = N3.frac (-916077481319693293909588812699025960867887656349115891332852124150113018277825463374604871228114531523715301354946847159274280889424830785520666277397836685895) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02667b689d7d4cdd
  have hBridge9 : q11EdgeS005G024082P01AtanSeries.hi = N3.frac (-916077481291569461155142510459629462093038668061259399595060675008863548338622529252388690670127789474893928133714966160889658531681520986947242270437238021561) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_238be391e38f6c0d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-916077481319693293909588812699025960867887656349115891332852124150113018277825463374604871228114531523715301354946847159274280889424830785520666277397836685895 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G024082P01AtanSeries.lo) = N3.frac (3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-916077481291569461155142510459629462093038668061259399595060675008863548338622529252388690670127789474893928133714966160889658531681520986947242270437238021561 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G024082P01AtanSeries.hi) = N3.frac (3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G024082P01AtanShifted.lo = N3.frac (3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58144341e9770ea6
  have hBridge21 : q11EdgeS005G024082P01AtanShifted.hi = N3.frac (3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_381f18a1ef3723a0
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G024082P01AtanSeries.lo) = q11EdgeS005G024082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G024082P01AtanSeries.hi) = q11EdgeS005G024082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G024082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c022abf14fc72e76 : q11EdgeS005G024082P01AtanPositive.lo = N3.frac (3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c21db4f6f40c7e7 : q11EdgeS005G024082P01AtanPositive.hi = N3.frac (3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P01AtanPositive_exact : atanP q11EdgeS005G024082P01AtanMagnitude = q11EdgeS005G024082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082P01AtanMagnitude q11EdgeS005G024082P01AtanReduced q11EdgeS005G024082P01AtanShifted q11EdgeS005G024082P01AtanPositive
    q11EdgeS005G024082P01AtanReduced_exact q11EdgeS005G024082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P01AtanMagnitude = N3.frac (3131518026852705283753) (14315785525975000000000) := by simp only [q11EdgeS005G024082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (14315785525975000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (3131518026852705283753 : Int) * 1 ≤ (1 : Int) * 14315785525975000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P01AtanShifted.lo = N3.frac (3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58144341e9770ea6
  have hBridge10 : q11EdgeS005G024082P01AtanShifted.hi = N3.frac (3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_381f18a1ef3723a0
  have hBridge11 : q11EdgeS005G024082P01AtanPositive.lo = N3.frac (3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c022abf14fc72e76
  have hBridge12 : q11EdgeS005G024082P01AtanPositive.hi = N3.frac (3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c21db4f6f40c7e7
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G024082P01AtanShifted.lo = q11EdgeS005G024082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G024082P01AtanShifted.hi = q11EdgeS005G024082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G024082P01AtanValue_exact : atanI q11EdgeS005G024082P01AtanArgument = q11EdgeS005G024082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G024082P01AtanArgument q11EdgeS005G024082P01AtanMagnitude q11EdgeS005G024082P01AtanPositive q11EdgeS005G024082P01AtanValue
    q11EdgeS005G024082P01AtanMagnitude_exact q11EdgeS005G024082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P01AtanArgument = N3.frac (-3131518026852705283753) (14315785525975000000000) := by simp only [q11EdgeS005G024082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (14315785525975000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-3131518026852705283753 : Int) * 1 < (0 : Int) * 14315785525975000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P01AtanPositive.lo = N3.frac (3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c022abf14fc72e76
  have hBridge10 : q11EdgeS005G024082P01AtanPositive.hi = N3.frac (3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c21db4f6f40c7e7
  have hBridge11 : (-q11EdgeS005G024082P01AtanPositive.hi) = N3.frac (-3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-236783892965 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10018985623659087723994433313148270993087921982122120249153921867090087796123680662562579060342550785802632057035485433463727084844926157906370862554846193672393453416210235392 rfl
  have hInt14 : (-3175387663539551585603055726928515139734673531859761563724507684775278472723473765256434528219739243237602160197572632461907143551898536935394024056697753293267454033709879283 : Int) * 1099511627776 < ((-236783892965 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4726002369609083329479979676211649388071942114278865095073564100498946889781175869909111070539484490083537011617108906397292047266014595102347489971497998327606546583789764607 rfl
  have hBridge15 : (rdn (-q11EdgeS005G024082P01AtanPositive.hi)) = N3.frac (-236783892965) 1099511627776 := root129_rdn_cert (-236783892965 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G024082P01AtanPositive.lo) = N3.frac (-3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-236783892963 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10018985689978631079040456843648490115986170679190019263319411553069646598215336813892189323716365666217645598914877967417144155740435345774169379273468364283924862352937189375 rfl
  have hInt19 : (-3175387663526141097085155610790289030374397818613043746784118150893022676113386534847757074655469116216578642100672205080308153670826892701390072031832580950756525202192347149 : Int) * 1099511627776 ≤ (-236783892963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4726002303289539974433956145711430265173693417210966080908074414519388087689519718579500807165669609668523469737716372443874976370505407234548973252875827716075137647062810624 rfl
  have hBridge20 : (rup (-q11EdgeS005G024082P01AtanPositive.lo)) = N3.frac (-236783892963) 1099511627776 := root129_rup_cert (-236783892963 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G024082P01AtanValue.lo = N3.frac (-236783892965) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G024082P01AtanValue.hi = N3.frac (-236783892963) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-236783892965 : Int) * 1099511627776 = (-236783892965 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G024082P01AtanPositive.hi)) = q11EdgeS005G024082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-236783892963 : Int) * 1099511627776 = (-236783892963 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G024082P01AtanPositive.lo)) = q11EdgeS005G024082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G024082P01 : EV := ⟨⟨((21691474815 : Rat) / 549755813888), ((21691474817 : Rat) / 549755813888)⟩, ⟨((-117073277185 : Rat) / 549755813888), ((-468293108721 : Rat) / 2199023255552)⟩, ⟨((-236783892965 : Rat) / 1099511627776), ((-236783892963 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G024082P01AtU_exact : edge q11EdgeS005G024082P01U q11EdgeS005G024082Y = q11EdgeS005G024082P01 := by
  refine q11Edge082_exact q11EdgeS005G024082P01U q11EdgeS005G024082Y q11EdgeS005G024082P01LogArgument q11EdgeS005G024082P01AtanArgument q11EdgeS005G024082P01LogValue q11EdgeS005G024082P01AtanValue q11EdgeS005G024082P01
    q11EdgeS005G024082P01LogArgument_exact q11EdgeS005G024082P01AtanArgument_exact q11EdgeS005G024082P01LogValue_exact q11EdgeS005G024082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P01U = N3.frac (-3131518026852705283753) (18132174460877199702500) := by simp only [q11EdgeS005G024082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (18132174460877199702500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-3131518026852705283753 : Int) * 1 < (0 : Int) * 18132174460877199702500 := by decide +kernel
  have hBridge19 : q11EdgeS005G024082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 7252869784350879881 ≤ (5726314210390000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G024082P01LogValue.lo = N3.frac (-117073277185) (274877906944) := by simp only [q11EdgeS005G024082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G024082P01LogValue.hi = N3.frac (-468293108721) (1099511627776) := by simp only [q11EdgeS005G024082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-117073277185 : Int) * (549755813888 : Int) = (-117073277185 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P01LogValue.lo) = N3.frac (-117073277185) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-468293108721 : Int) * (2199023255552 : Int) = (-468293108721 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P01LogValue.hi) = N3.frac (-468293108721) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G024082P01AtanValue.lo = N3.frac (-236783892965) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G024082P01AtanValue.hi = N3.frac (-236783892963) (1099511627776) := by simp only [q11EdgeS005G024082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-468293108721 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2667316364273 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P01LogValue.hi) - (1 : Rat)) = N3.frac (-2667316364273) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (18132174460877199702500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (39873073313195010147480795873280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3131518026852705283753 : Int) * (-2667316364273 : Int) * (39873073313195010147480795873280000 : Int) = (8352749278040116642354428776556569 : Int) * 18132174460877199702500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P01LogValue.hi) - (1 : Rat))) = N3.frac (8352749278040116642354428776556569) (39873073313195010147480795873280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5726314210390000000 : Int) * (-236783892965 : Int) * (62301677051867203355438743552 : Int) = (-10592960711538626960205859375 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G024082Y * q11EdgeS005G024082P01AtanValue.lo) = N3.frac (-10592960711538626960205859375) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (39873073313195010147480795873280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (39873073313195010147480795873280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((8352749278040116642354428776556569 : Int) * 62301677051867203355438743552 + (-10592960711538626960205859375 : Int) * 39873073313195010147480795873280000) * (39873073313195010147480795873280000 : Int) = (1573254422655395387822678776556569 : Int) * 39873073313195010147480795873280000 * 62301677051867203355438743552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P01AtanValue.lo)) = N3.frac (1573254422655395387822678776556569) (39873073313195010147480795873280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-117073277185 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-666829091073 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P01LogValue.lo) - (1 : Rat)) = N3.frac (-666829091073) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (18132174460877199702500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (9968268328298752536870198968320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3131518026852705283753 : Int) * (-666829091073 : Int) * (9968268328298752536870198968320000 : Int) = (2088187319524903871216157544236969 : Int) * 18132174460877199702500 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P01LogValue.lo) - (1 : Rat))) = N3.frac (2088187319524903871216157544236969) (9968268328298752536870198968320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5726314210390000000 : Int) * (-236783892963 : Int) * (62301677051867203355438743552 : Int) = (-10592960711449153300668515625 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G024082Y * q11EdgeS005G024082P01AtanValue.hi) = N3.frac (-10592960711449153300668515625) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (9968268328298752536870198968320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (9968268328298752536870198968320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2088187319524903871216157544236969 : Int) * 62301677051867203355438743552 + (-10592960711449153300668515625 : Int) * 9968268328298752536870198968320000) * (9968268328298752536870198968320000 : Int) = (393313605693039343109195044236969 : Int) * 9968268328298752536870198968320000 * 62301677051867203355438743552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P01AtanValue.hi)) = N3.frac (393313605693039343109195044236969) (9968268328298752536870198968320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (39873073313195010147480795873280000 : Nat) := by decide +kernel
  have hInt79 : (43382949630 : Int) * 39873073313195010147480795873280000 ≤ (1573254422655395387822678776556569 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1573254422655395387822678776556569 : Int) * 1099511627776 < ((43382949630 : Int)+1) * 39873073313195010147480795873280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P01AtanValue.lo))) = N3.frac (43382949630) 1099511627776 := root129_rdn_cert (43382949630 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (9968268328298752536870198968320000 : Nat) := by decide +kernel
  have hInt83 : ((43382949634 : Int)-1) * 9968268328298752536870198968320000 < (393313605693039343109195044236969 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (393313605693039343109195044236969 : Int) * 1099511627776 ≤ (43382949634 : Int) * 9968268328298752536870198968320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P01AtanValue.hi))) = N3.frac (43382949634) 1099511627776 := root129_rup_cert (43382949634 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G024082P01.g.lo = N3.frac (21691474815) (549755813888) := by simp only [q11EdgeS005G024082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (43382949630 : Int) * 549755813888 = (21691474815 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P01AtanValue.lo))) = q11EdgeS005G024082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G024082P01.g.hi = N3.frac (21691474817) (549755813888) := by simp only [q11EdgeS005G024082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (43382949634 : Int) * 549755813888 = (21691474817 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G024082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P01AtanValue.hi))) = q11EdgeS005G024082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G024082P01.l.lo = N3.frac (-117073277185) (549755813888) := by simp only [q11EdgeS005G024082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-117073277185 : Int) * 549755813888 = (-117073277185 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P01LogValue.lo) = q11EdgeS005G024082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G024082P01.l.hi = N3.frac (-468293108721) (2199023255552) := by simp only [q11EdgeS005G024082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-468293108721 : Int) * 2199023255552 = (-468293108721 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P01LogValue.hi) = q11EdgeS005G024082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G024082P01.a.lo = N3.frac (-236783892965) (1099511627776) := by simp only [q11EdgeS005G024082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-236783892965 : Int) * 1099511627776 = (-236783892965 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G024082P01AtanValue.lo = q11EdgeS005G024082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G024082P01.a.hi = N3.frac (-236783892963) (1099511627776) := by simp only [q11EdgeS005G024082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-236783892963 : Int) * 1099511627776 = (-236783892963 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G024082P01AtanValue.hi = q11EdgeS005G024082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G024082P01_exact : edge (q11EdgeS005G024082X - pinnedEdge 1) q11EdgeS005G024082Y = q11EdgeS005G024082P01 := by
  rw [q11EdgeS005G024082P01U_exact]
  exact q11EdgeS005G024082P01AtU_exact

end Li2Lean.P0.Q11Data
end
