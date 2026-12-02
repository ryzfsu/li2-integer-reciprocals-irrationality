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

def q11EdgeS005G024082P07U : Rat := ((-4182662218127651265157 : Rat) / 4533043615219299925625)
def q11EdgeS005G024082P07LogArgument : Rat := ((30303520432559730484201751384448182722234649 : Rat) / 20548484417480460480296854726129130531640625)
def q11EdgeS005G024082P07AtanArgument : Rat := ((-4182662218127651265157 : Rat) / 3578946381493750000000)
theorem q11EdgeS005G024082P07U_exact : q11EdgeS005G024082X - pinnedEdge 7 = q11EdgeS005G024082P07U := by
  have hBridge1 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4533043615219299925625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7336094791952489209369 : Int) * 32 - (36 : Int) * 36264348921754399405000) * (4533043615219299925625 : Int) = (-4182662218127651265157 : Int) * 36264348921754399405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082X - pinnedEdge 7) = N3.frac (-4182662218127651265157) (4533043615219299925625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G024082P07U = N3.frac (-4182662218127651265157) (4533043615219299925625) := by simp only [q11EdgeS005G024082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4533043615219299925625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4533043615219299925625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-4182662218127651265157 : Int) * 4533043615219299925625 = (-4182662218127651265157 : Int) * 4533043615219299925625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G024082X - pinnedEdge 7) = q11EdgeS005G024082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G024082P07LogArgument_exact : q11EdgeS005G024082P07U ^ 2 + q11EdgeS005G024082Y ^ 2 = q11EdgeS005G024082P07LogArgument := by
  have hBridge1 : q11EdgeS005G024082P07U = N3.frac (-4182662218127651265157) (4533043615219299925625) := by simp only [q11EdgeS005G024082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4533043615219299925625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (4533043615219299925625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (20548484417480460480296854726129130531640625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4182662218127651265157 : Int) * (-4182662218127651265157 : Int) * (20548484417480460480296854726129130531640625 : Int) = (17494663230952523771720462321948182722234649 : Int) * 4533043615219299925625 * 4533043615219299925625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P07U * q11EdgeS005G024082P07U) = N3.frac (17494663230952523771720462321948182722234649) (20548484417480460480296854726129130531640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P07U ^ 2) = (q11EdgeS005G024082P07U * q11EdgeS005G024082P07U) := pow_two q11EdgeS005G024082P07U
  have hBridge8 : (q11EdgeS005G024082P07U ^ 2) = N3.frac (17494663230952523771720462321948182722234649) (20548484417480460480296854726129130531640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52604120108749978829559948098890574161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5726314210390000000 : Int) * (5726314210390000000 : Int) * (52604120108749978829559948098890574161 : Int) = (32790674436114449183952100000000000000 : Int) * 7252869784350879881 * 7252869784350879881 := by decide +kernel
  have hBridge14 : (q11EdgeS005G024082Y * q11EdgeS005G024082Y) = N3.frac (32790674436114449183952100000000000000) (52604120108749978829559948098890574161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G024082Y ^ 2) = (q11EdgeS005G024082Y * q11EdgeS005G024082Y) := pow_two q11EdgeS005G024082Y
  have hBridge16 : (q11EdgeS005G024082Y ^ 2) = N3.frac (32790674436114449183952100000000000000) (52604120108749978829559948098890574161) := hBridge15.trans hBridge14
  have hInt17 : (20548484417480460480296854726129130531640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52604120108749978829559948098890574161 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (20548484417480460480296854726129130531640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((17494663230952523771720462321948182722234649 : Int) * 52604120108749978829559948098890574161 + (32790674436114449183952100000000000000 : Int) * 20548484417480460480296854726129130531640625) * (20548484417480460480296854726129130531640625 : Int) = (30303520432559730484201751384448182722234649 : Int) * 20548484417480460480296854726129130531640625 * 52604120108749978829559948098890574161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G024082P07U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = N3.frac (30303520432559730484201751384448182722234649) (20548484417480460480296854726129130531640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082P07LogArgument = N3.frac (30303520432559730484201751384448182722234649) (20548484417480460480296854726129130531640625) := by simp only [q11EdgeS005G024082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (20548484417480460480296854726129130531640625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (20548484417480460480296854726129130531640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30303520432559730484201751384448182722234649 : Int) * 20548484417480460480296854726129130531640625 = (30303520432559730484201751384448182722234649 : Int) * 20548484417480460480296854726129130531640625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G024082P07U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = q11EdgeS005G024082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G024082P07AtanArgument_exact : q11EdgeS005G024082P07U / q11EdgeS005G024082Y = q11EdgeS005G024082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G024082P07U = N3.frac (-4182662218127651265157) (4533043615219299925625) := by simp only [q11EdgeS005G024082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4533043615219299925625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3578946381493750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5726314210390000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4182662218127651265157 : Int) * 7252869784350879881 * (3578946381493750000000 : Int) = (-4182662218127651265157 : Int) * 4533043615219299925625 * (5726314210390000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P07U / q11EdgeS005G024082Y) = N3.frac (-4182662218127651265157) (3578946381493750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G024082P07AtanArgument = N3.frac (-4182662218127651265157) (3578946381493750000000) := by simp only [q11EdgeS005G024082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3578946381493750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3578946381493750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-4182662218127651265157 : Int) * 3578946381493750000000 = (-4182662218127651265157 : Int) * 3578946381493750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P07U / q11EdgeS005G024082Y) = q11EdgeS005G024082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G024082P07LogK : Int := 1
def q11EdgeS005G024082P07LogDown : Rat := ((810742836337 : Rat) / 1099511627776)
def q11EdgeS005G024082P07LogUp : Rat := ((405371418169 : Rat) / 549755813888)
def q11EdgeS005G024082P07LogY : Rat := ((-288768791439 : Rat) / 1910254464113)
theorem q11EdgeS005G024082P07LogK_exact : logRed q11EdgeS005G024082P07LogArgument = q11EdgeS005G024082P07LogK := by
  have hBridge1 : q11EdgeS005G024082P07LogArgument = N3.frac (30303520432559730484201751384448182722234649) (20548484417480460480296854726129130531640625) := by simp only [q11EdgeS005G024082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (20548484417480460480296854726129130531640625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (7678789421265602794261252777139843896345974 : Int) * 30303520432559730484201751384448182722234649 + (-11324161305380466304577205928389526073993621 : Int) * 20548484417480460480296854726129130531640625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G024082P07LogArgument.num = (30303520432559730484201751384448182722234649 : Int) ∧ q11EdgeS005G024082P07LogArgument.den = (20548484417480460480296854726129130531640625 : Nat) := N3.canonical hInt2 (7678789421265602794261252777139843896345974) (-11324161305380466304577205928389526073993621) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 30303520432559730484201751384448182722234649 := by decide +kernel
  have hInt6 : (30303520432559730484201751384448182722234649 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 30303520432559730484201751384448182722234649 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 20548484417480460480296854726129130531640625 := by decide +kernel
  have hInt9 : (20548484417480460480296854726129130531640625 : Nat) < 2 ^ (143 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 20548484417480460480296854726129130531640625 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (20548484417480460480296854726129130531640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (41096968834960920960593709452258261063281250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30303520432559730484201751384448182722234649 : Int) * 1 * (41096968834960920960593709452258261063281250 : Int) = (30303520432559730484201751384448182722234649 : Int) * 20548484417480460480296854726129130531640625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P07LogArgument / pow2z (1 : Int)) = N3.frac (30303520432559730484201751384448182722234649) (41096968834960920960593709452258261063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (41096968834960920960593709452258261063281250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (30303520432559730484201751384448182722234649 : Int) * 3 ≤ (4 : Int) * 41096968834960920960593709452258261063281250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G024082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (41096968834960920960593709452258261063281250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 41096968834960920960593709452258261063281250 ≤ (30303520432559730484201751384448182722234649 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G024082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 143 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G024082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G024082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 30303520432559730484201751384448182722234649 : Int) - (Nat.log2 20548484417480460480296854726129130531640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G024082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G024082P07LogDown_exact : rdn (q11EdgeS005G024082P07LogArgument / pow2z q11EdgeS005G024082P07LogK) = q11EdgeS005G024082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G024082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G024082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P07LogArgument = N3.frac (30303520432559730484201751384448182722234649) (20548484417480460480296854726129130531640625) := by simp only [q11EdgeS005G024082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20548484417480460480296854726129130531640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41096968834960920960593709452258261063281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30303520432559730484201751384448182722234649 : Int) * 1 * (41096968834960920960593709452258261063281250 : Int) = (30303520432559730484201751384448182722234649 : Int) * 20548484417480460480296854726129130531640625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P07LogArgument / pow2z q11EdgeS005G024082P07LogK) = N3.frac (30303520432559730484201751384448182722234649) (41096968834960920960593709452258261063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (41096968834960920960593709452258261063281250 : Nat) := by decide +kernel
  have hInt17 : (810742836337 : Int) * 41096968834960920960593709452258261063281250 ≤ (30303520432559730484201751384448182722234649 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (30303520432559730484201751384448182722234649 : Int) * 1099511627776 < ((810742836337 : Int)+1) * 41096968834960920960593709452258261063281250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G024082P07LogArgument / pow2z q11EdgeS005G024082P07LogK)) = N3.frac (810742836337) 1099511627776 := root129_rdn_cert (810742836337 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082P07LogDown = N3.frac (810742836337) (1099511627776) := by simp only [q11EdgeS005G024082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (810742836337 : Int) * 1099511627776 = (810742836337 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G024082P07LogArgument / pow2z q11EdgeS005G024082P07LogK)) = q11EdgeS005G024082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082P07LogUp_exact : rup (q11EdgeS005G024082P07LogArgument / pow2z q11EdgeS005G024082P07LogK) = q11EdgeS005G024082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G024082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G024082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P07LogArgument = N3.frac (30303520432559730484201751384448182722234649) (20548484417480460480296854726129130531640625) := by simp only [q11EdgeS005G024082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (20548484417480460480296854726129130531640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (41096968834960920960593709452258261063281250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30303520432559730484201751384448182722234649 : Int) * 1 * (41096968834960920960593709452258261063281250 : Int) = (30303520432559730484201751384448182722234649 : Int) * 20548484417480460480296854726129130531640625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P07LogArgument / pow2z q11EdgeS005G024082P07LogK) = N3.frac (30303520432559730484201751384448182722234649) (41096968834960920960593709452258261063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (41096968834960920960593709452258261063281250 : Nat) := by decide +kernel
  have hInt17 : ((810742836338 : Int)-1) * 41096968834960920960593709452258261063281250 < (30303520432559730484201751384448182722234649 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (30303520432559730484201751384448182722234649 : Int) * 1099511627776 ≤ (810742836338 : Int) * 41096968834960920960593709452258261063281250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G024082P07LogArgument / pow2z q11EdgeS005G024082P07LogK)) = N3.frac (810742836338) 1099511627776 := root129_rup_cert (810742836338 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082P07LogUp = N3.frac (405371418169) (549755813888) := by simp only [q11EdgeS005G024082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (810742836338 : Int) * 549755813888 = (405371418169 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G024082P07LogArgument / pow2z q11EdgeS005G024082P07LogK)) = q11EdgeS005G024082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082P07LogY_exact : logCoordinate q11EdgeS005G024082P07LogDown = q11EdgeS005G024082P07LogY := by
  have hBridge1 : q11EdgeS005G024082P07LogDown = N3.frac (810742836337) (1099511627776) := by simp only [q11EdgeS005G024082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((810742836337 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-288768791439 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082P07LogDown - (1 : Rat)) = N3.frac (-288768791439) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((810742836337 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1910254464113 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P07LogDown + (1 : Rat)) = N3.frac (1910254464113) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-288768791439 : Int) * 1099511627776 * (1910254464113 : Int) = (-288768791439 : Int) * 1099511627776 * (1910254464113 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G024082P07LogDown - (1 : Rat)) / (q11EdgeS005G024082P07LogDown + (1 : Rat))) = N3.frac (-288768791439) (1910254464113) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G024082P07LogDown = ((q11EdgeS005G024082P07LogDown - (1 : Rat)) / (q11EdgeS005G024082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G024082P07LogDown = N3.frac (-288768791439) (1910254464113) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G024082P07LogY = N3.frac (-288768791439) (1910254464113) := by simp only [q11EdgeS005G024082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-288768791439 : Int) * 1910254464113 = (-288768791439 : Int) * 1910254464113 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G024082P07LogDown = q11EdgeS005G024082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G024082P07LogH0 : Rat := ((251023456781921248317606052408536290581533774967540078534101212892965466646362478910774682919325517509706717813963508002660748 : Rat) / 249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865)
def q11EdgeS005G024082P07LogH1 : Rat := ((69215328213848166306939192743411820794224354273685588848078228328432244448880011523308306861897063969 : Rat) / 204791426137225467939199969823963736943369415225517540727364688893135431385863580201323004558762410755)
def q11EdgeS005G024082P07LogH2 : Rat := ((3803609543384362925644143245919214850063427346290204787383603222570836099168 : Rat) / 18707168976456152019614817371398623069315780671711353633027992844020453874465)
def q11EdgeS005G024082P07LogH3 : Rat := ((149125016432946170335697597995679100195505830011255 : Rat) / 1025311003633088264059342081240370051529566242710797)
def q11EdgeS005G024082P07LogH4 : Rat := ((40890280028482358970860948 : Rat) / 361258139648700835682800131)
def q11EdgeS005G024082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P07LogP1 : Rat := ((83387414909140679690721 : Rat) / 3649072117663644804876769)
def q11EdgeS005G024082P07LogP2 : Rat := ((6953460965229177309759863439494159356213499841 : Rat) / 13315727319910237195575871184939870799085275879361)
def q11EdgeS005G024082P07LogP3 : Rat := ((579831134562079241339703134583101571722186672063390533096276862675361 : Rat) / 48590049289496498752246278886749670309911118627821697748124656737715464609)
def q11EdgeS005G024082P07LogP4 : Rat := ((48350619394965882180010370139815321255959106672482671752961641222149767021914906974107025281 : Rat) / 177308594058203868345627679501267304712873952576205662967415315058991715485596173334478791825768321)
def q11EdgeS005G024082P07LogP5 : Rat := ((4031833160601964513426386745220875318325630969757648506981975035856438870197012237221385431220796176700684408117601 : Rat) / 647011846799933538388299833635580220856612024397842546411837790530524537175686675066764818649559577804672012369741149034849)
def q11EdgeS005G024082P07LogP6 : Rat := ((336204144607548044123652569042365044356695047409016019416283020995527471885479480702945758586886969962732126267571113801436320050476480321 : Rat) / 2360992889955699203208393892158995170550053293250587984763495982907440731343511796571377378105753905095715546649761530856235863200705731272731522881)
theorem q11EdgeS005G024082P07LogH6_exact : hsum (q11EdgeS005G024082P07LogY ^ 2) 6 0 = q11EdgeS005G024082P07LogH6 := by
  have hBridge1 : q11EdgeS005G024082P07LogY = N3.frac (-288768791439) (1910254464113) := by simp only [q11EdgeS005G024082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-288768791439 : Int) * (-288768791439 : Int) * (3649072117663644804876769 : Int) = (83387414909140679690721 : Int) * 1910254464113 * 1910254464113 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) = N3.frac (83387414909140679690721) (3649072117663644804876769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P07LogY ^ 2) = (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) := pow_two q11EdgeS005G024082P07LogY
  have hBridge8 : (q11EdgeS005G024082P07LogY ^ 2) = N3.frac (83387414909140679690721) (3649072117663644804876769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G024082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G024082P07LogH5_exact : hsum (q11EdgeS005G024082P07LogY ^ 2) 5 1 = q11EdgeS005G024082P07LogH5 := by
  have hBridge1 : q11EdgeS005G024082P07LogY = N3.frac (-288768791439) (1910254464113) := by simp only [q11EdgeS005G024082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-288768791439 : Int) * (-288768791439 : Int) * (3649072117663644804876769 : Int) = (83387414909140679690721 : Int) * 1910254464113 * 1910254464113 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) = N3.frac (83387414909140679690721) (3649072117663644804876769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P07LogY ^ 2) = (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) := pow_two q11EdgeS005G024082P07LogY
  have hBridge8 : (q11EdgeS005G024082P07LogY ^ 2) = N3.frac (83387414909140679690721) (3649072117663644804876769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (83387414909140679690721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3649072117663644804876769 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH6)) = q11EdgeS005G024082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P07LogY ^ 2) 5 0 q11EdgeS005G024082P07LogH6 q11EdgeS005G024082P07LogH5 q11EdgeS005G024082P07LogH6_exact hBridge32
theorem q11EdgeS005G024082P07LogH4_exact : hsum (q11EdgeS005G024082P07LogY ^ 2) 4 2 = q11EdgeS005G024082P07LogH4 := by
  have hBridge1 : q11EdgeS005G024082P07LogY = N3.frac (-288768791439) (1910254464113) := by simp only [q11EdgeS005G024082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-288768791439 : Int) * (-288768791439 : Int) * (3649072117663644804876769 : Int) = (83387414909140679690721 : Int) * 1910254464113 * 1910254464113 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) = N3.frac (83387414909140679690721) (3649072117663644804876769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P07LogY ^ 2) = (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) := pow_two q11EdgeS005G024082P07LogY
  have hBridge8 : (q11EdgeS005G024082P07LogY ^ 2) = N3.frac (83387414909140679690721) (3649072117663644804876769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P07LogH4 = N3.frac (40890280028482358970860948) (361258139648700835682800131) := by simp only [q11EdgeS005G024082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40139793294300092853644459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (83387414909140679690721 : Int) * (1 : Int) * (40139793294300092853644459 : Int) = (83387414909140679690721 : Int) * 3649072117663644804876769 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH5) = N3.frac (83387414909140679690721) (40139793294300092853644459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40139793294300092853644459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (361258139648700835682800131 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40139793294300092853644459 + (83387414909140679690721 : Int) * 9) * (361258139648700835682800131 : Int) = (40890280028482358970860948 : Int) * 9 * 40139793294300092853644459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH5)) = N3.frac (40890280028482358970860948) (361258139648700835682800131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (361258139648700835682800131 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (361258139648700835682800131 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40890280028482358970860948 : Int) * 361258139648700835682800131 = (40890280028482358970860948 : Int) * 361258139648700835682800131 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH5)) = q11EdgeS005G024082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P07LogY ^ 2) 4 1 q11EdgeS005G024082P07LogH5 q11EdgeS005G024082P07LogH4 q11EdgeS005G024082P07LogH5_exact hBridge32
theorem q11EdgeS005G024082P07LogH3_exact : hsum (q11EdgeS005G024082P07LogY ^ 2) 3 3 = q11EdgeS005G024082P07LogH3 := by
  have hBridge1 : q11EdgeS005G024082P07LogY = N3.frac (-288768791439) (1910254464113) := by simp only [q11EdgeS005G024082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-288768791439 : Int) * (-288768791439 : Int) * (3649072117663644804876769 : Int) = (83387414909140679690721 : Int) * 1910254464113 * 1910254464113 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) = N3.frac (83387414909140679690721) (3649072117663644804876769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P07LogY ^ 2) = (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) := pow_two q11EdgeS005G024082P07LogY
  have hBridge8 : (q11EdgeS005G024082P07LogY ^ 2) = N3.frac (83387414909140679690721) (3649072117663644804876769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P07LogH3 = N3.frac (149125016432946170335697597995679100195505830011255) (1025311003633088264059342081240370051529566242710797) := by simp only [q11EdgeS005G024082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P07LogH4 = N3.frac (40890280028482358970860948) (361258139648700835682800131) := by simp only [q11EdgeS005G024082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (361258139648700835682800131 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (146473000519012609151334583034338578789938034672971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (83387414909140679690721 : Int) * (40890280028482358970860948 : Int) * (146473000519012609151334583034338578789938034672971 : Int) = (378859416276223026337573565905788772223970762612 : Int) * 3649072117663644804876769 * 361258139648700835682800131 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH4) = N3.frac (378859416276223026337573565905788772223970762612) (146473000519012609151334583034338578789938034672971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (146473000519012609151334583034338578789938034672971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1025311003633088264059342081240370051529566242710797 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 146473000519012609151334583034338578789938034672971 + (378859416276223026337573565905788772223970762612 : Int) * 7) * (1025311003633088264059342081240370051529566242710797 : Int) = (149125016432946170335697597995679100195505830011255 : Int) * 7 * 146473000519012609151334583034338578789938034672971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH4)) = N3.frac (149125016432946170335697597995679100195505830011255) (1025311003633088264059342081240370051529566242710797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1025311003633088264059342081240370051529566242710797 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1025311003633088264059342081240370051529566242710797 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (149125016432946170335697597995679100195505830011255 : Int) * 1025311003633088264059342081240370051529566242710797 = (149125016432946170335697597995679100195505830011255 : Int) * 1025311003633088264059342081240370051529566242710797 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH4)) = q11EdgeS005G024082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P07LogY ^ 2) 3 2 q11EdgeS005G024082P07LogH4 q11EdgeS005G024082P07LogH3 q11EdgeS005G024082P07LogH4_exact hBridge32
theorem q11EdgeS005G024082P07LogH2_exact : hsum (q11EdgeS005G024082P07LogY ^ 2) 2 4 = q11EdgeS005G024082P07LogH2 := by
  have hBridge1 : q11EdgeS005G024082P07LogY = N3.frac (-288768791439) (1910254464113) := by simp only [q11EdgeS005G024082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-288768791439 : Int) * (-288768791439 : Int) * (3649072117663644804876769 : Int) = (83387414909140679690721 : Int) * 1910254464113 * 1910254464113 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) = N3.frac (83387414909140679690721) (3649072117663644804876769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P07LogY ^ 2) = (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) := pow_two q11EdgeS005G024082P07LogY
  have hBridge8 : (q11EdgeS005G024082P07LogY ^ 2) = N3.frac (83387414909140679690721) (3649072117663644804876769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P07LogH2 = N3.frac (3803609543384362925644143245919214850063427346290204787383603222570836099168) (18707168976456152019614817371398623069315780671711353633027992844020453874465) := by simp only [q11EdgeS005G024082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P07LogH3 = N3.frac (149125016432946170335697597995679100195505830011255) (1025311003633088264059342081240370051529566242710797) := by simp only [q11EdgeS005G024082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1025311003633088264059342081240370051529566242710797 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3741433795291230403922963474279724613863156134342270726605598568804090774893 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (83387414909140679690721 : Int) * (149125016432946170335697597995679100195505830011255 : Int) * (3741433795291230403922963474279724613863156134342270726605598568804090774893 : Int) = (12435149618626504344235954327898047240054242389586812155600930753349064855 : Int) * 3649072117663644804876769 * 1025311003633088264059342081240370051529566242710797 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH3) = N3.frac (12435149618626504344235954327898047240054242389586812155600930753349064855) (3741433795291230403922963474279724613863156134342270726605598568804090774893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3741433795291230403922963474279724613863156134342270726605598568804090774893 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18707168976456152019614817371398623069315780671711353633027992844020453874465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3741433795291230403922963474279724613863156134342270726605598568804090774893 + (12435149618626504344235954327898047240054242389586812155600930753349064855 : Int) * 5) * (18707168976456152019614817371398623069315780671711353633027992844020453874465 : Int) = (3803609543384362925644143245919214850063427346290204787383603222570836099168 : Int) * 5 * 3741433795291230403922963474279724613863156134342270726605598568804090774893 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH3)) = N3.frac (3803609543384362925644143245919214850063427346290204787383603222570836099168) (18707168976456152019614817371398623069315780671711353633027992844020453874465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18707168976456152019614817371398623069315780671711353633027992844020453874465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18707168976456152019614817371398623069315780671711353633027992844020453874465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3803609543384362925644143245919214850063427346290204787383603222570836099168 : Int) * 18707168976456152019614817371398623069315780671711353633027992844020453874465 = (3803609543384362925644143245919214850063427346290204787383603222570836099168 : Int) * 18707168976456152019614817371398623069315780671711353633027992844020453874465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH3)) = q11EdgeS005G024082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P07LogY ^ 2) 2 3 q11EdgeS005G024082P07LogH3 q11EdgeS005G024082P07LogH2 q11EdgeS005G024082P07LogH3_exact hBridge32
theorem q11EdgeS005G024082P07LogH1_exact : hsum (q11EdgeS005G024082P07LogY ^ 2) 1 5 = q11EdgeS005G024082P07LogH1 := by
  have hBridge1 : q11EdgeS005G024082P07LogY = N3.frac (-288768791439) (1910254464113) := by simp only [q11EdgeS005G024082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-288768791439 : Int) * (-288768791439 : Int) * (3649072117663644804876769 : Int) = (83387414909140679690721 : Int) * 1910254464113 * 1910254464113 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) = N3.frac (83387414909140679690721) (3649072117663644804876769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P07LogY ^ 2) = (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) := pow_two q11EdgeS005G024082P07LogY
  have hBridge8 : (q11EdgeS005G024082P07LogY ^ 2) = N3.frac (83387414909140679690721) (3649072117663644804876769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P07LogH1 = N3.frac (69215328213848166306939192743411820794224354273685588848078228328432244448880011523308306861897063969) (204791426137225467939199969823963736943369415225517540727364688893135431385863580201323004558762410755) := by simp only [q11EdgeS005G024082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P07LogH2 = N3.frac (3803609543384362925644143245919214850063427346290204787383603222570836099168) (18707168976456152019614817371398623069315780671711353633027992844020453874465) := by simp only [q11EdgeS005G024082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18707168976456152019614817371398623069315780671711353633027992844020453874465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68263808712408489313066656607987912314456471741839180242454896297711810461954526733774334852920803585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (83387414909140679690721 : Int) * (3803609543384362925644143245919214850063427346290204787383603222570836099168 : Int) * (68263808712408489313066656607987912314456471741839180242454896297711810461954526733774334852920803585 : Int) = (317173167146558997957512045141302826589294177282136201874444010240144662308494929844657336325420128 : Int) * 3649072117663644804876769 * 18707168976456152019614817371398623069315780671711353633027992844020453874465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH2) = N3.frac (317173167146558997957512045141302826589294177282136201874444010240144662308494929844657336325420128) (68263808712408489313066656607987912314456471741839180242454896297711810461954526733774334852920803585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68263808712408489313066656607987912314456471741839180242454896297711810461954526733774334852920803585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (204791426137225467939199969823963736943369415225517540727364688893135431385863580201323004558762410755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68263808712408489313066656607987912314456471741839180242454896297711810461954526733774334852920803585 + (317173167146558997957512045141302826589294177282136201874444010240144662308494929844657336325420128 : Int) * 3) * (204791426137225467939199969823963736943369415225517540727364688893135431385863580201323004558762410755 : Int) = (69215328213848166306939192743411820794224354273685588848078228328432244448880011523308306861897063969 : Int) * 3 * 68263808712408489313066656607987912314456471741839180242454896297711810461954526733774334852920803585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH2)) = N3.frac (69215328213848166306939192743411820794224354273685588848078228328432244448880011523308306861897063969) (204791426137225467939199969823963736943369415225517540727364688893135431385863580201323004558762410755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (204791426137225467939199969823963736943369415225517540727364688893135431385863580201323004558762410755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (204791426137225467939199969823963736943369415225517540727364688893135431385863580201323004558762410755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (69215328213848166306939192743411820794224354273685588848078228328432244448880011523308306861897063969 : Int) * 204791426137225467939199969823963736943369415225517540727364688893135431385863580201323004558762410755 = (69215328213848166306939192743411820794224354273685588848078228328432244448880011523308306861897063969 : Int) * 204791426137225467939199969823963736943369415225517540727364688893135431385863580201323004558762410755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH2)) = q11EdgeS005G024082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P07LogY ^ 2) 1 4 q11EdgeS005G024082P07LogH2 q11EdgeS005G024082P07LogH1 q11EdgeS005G024082P07LogH2_exact hBridge32
theorem q11EdgeS005G024082P07LogH0_exact : hsum (q11EdgeS005G024082P07LogY ^ 2) 0 6 = q11EdgeS005G024082P07LogH0 := by
  have hBridge1 : q11EdgeS005G024082P07LogY = N3.frac (-288768791439) (1910254464113) := by simp only [q11EdgeS005G024082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-288768791439 : Int) * (-288768791439 : Int) * (3649072117663644804876769 : Int) = (83387414909140679690721 : Int) * 1910254464113 * 1910254464113 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) = N3.frac (83387414909140679690721) (3649072117663644804876769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P07LogY ^ 2) = (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) := pow_two q11EdgeS005G024082P07LogY
  have hBridge8 : (q11EdgeS005G024082P07LogY ^ 2) = N3.frac (83387414909140679690721) (3649072117663644804876769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P07LogH0 = N3.frac (251023456781921248317606052408536290581533774967540078534101212892965466646362478910774682919325517509706717813963508002660748) (249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865) := by simp only [q11EdgeS005G024082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P07LogH1 = N3.frac (69215328213848166306939192743411820794224354273685588848078228328432244448880011523308306861897063969) (204791426137225467939199969823963736943369415225517540727364688893135431385863580201323004558762410755) := by simp only [q11EdgeS005G024082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (204791426137225467939199969823963736943369415225517540727364688893135431385863580201323004558762410755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (83387414909140679690721 : Int) * (69215328213848166306939192743411820794224354273685588848078228328432244448880011523308306861897063969 : Int) * (249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865 : Int) = (1923895763946836038110616458837905551738145574370698165543663538713519833723109010070227739245080054907993051613165624243883 : Int) * 3649072117663644804876769 * 204791426137225467939199969823963736943369415225517540727364688893135431385863580201323004558762410755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH1) = N3.frac (1923895763946836038110616458837905551738145574370698165543663538713519833723109010070227739245080054907993051613165624243883) (249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865 + (1923895763946836038110616458837905551738145574370698165543663538713519833723109010070227739245080054907993051613165624243883 : Int) * 1) * (249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865 : Int) = (251023456781921248317606052408536290581533774967540078534101212892965466646362478910774682919325517509706717813963508002660748 : Int) * 1 * 249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH1)) = N3.frac (251023456781921248317606052408536290581533774967540078534101212892965466646362478910774682919325517509706717813963508002660748) (249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (251023456781921248317606052408536290581533774967540078534101212892965466646362478910774682919325517509706717813963508002660748 : Int) * 249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865 = (251023456781921248317606052408536290581533774967540078534101212892965466646362478910774682919325517509706717813963508002660748 : Int) * 249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P07LogY ^ 2) * q11EdgeS005G024082P07LogH1)) = q11EdgeS005G024082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P07LogY ^ 2) 0 5 q11EdgeS005G024082P07LogH1 q11EdgeS005G024082P07LogH0 q11EdgeS005G024082P07LogH1_exact hBridge32
theorem q11EdgeS005G024082P07LogP0_exact : (q11EdgeS005G024082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P07LogP0 := by
  have hBridge1 : q11EdgeS005G024082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G024082P07LogP1_exact : (q11EdgeS005G024082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P07LogP1 := by
  have hBridge1 : q11EdgeS005G024082P07LogP1 = N3.frac (83387414909140679690721) (3649072117663644804876769) := by simp only [q11EdgeS005G024082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P07LogY = N3.frac (-288768791439) (1910254464113) := by simp only [q11EdgeS005G024082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-288768791439 : Int) * (-288768791439 : Int) * (3649072117663644804876769 : Int) = (83387414909140679690721 : Int) * 1910254464113 * 1910254464113 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) = N3.frac (83387414909140679690721) (3649072117663644804876769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P07LogY ^ 2) = (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) := pow_two q11EdgeS005G024082P07LogY
  have hBridge10 : (q11EdgeS005G024082P07LogY ^ 2) = N3.frac (83387414909140679690721) (3649072117663644804876769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (83387414909140679690721 : Int) * (3649072117663644804876769 : Int) = (83387414909140679690721 : Int) * 1 * 3649072117663644804876769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P07LogP0 * (q11EdgeS005G024082P07LogY ^ 2)) = N3.frac (83387414909140679690721) (3649072117663644804876769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (83387414909140679690721 : Int) * 3649072117663644804876769 = (83387414909140679690721 : Int) * 3649072117663644804876769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P07LogP0 * (q11EdgeS005G024082P07LogY ^ 2)) = q11EdgeS005G024082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P07LogY ^ 2) 0 q11EdgeS005G024082P07LogP0 q11EdgeS005G024082P07LogP1 q11EdgeS005G024082P07LogP0_exact hBridge19
theorem q11EdgeS005G024082P07LogP2_exact : (q11EdgeS005G024082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P07LogP2 := by
  have hBridge1 : q11EdgeS005G024082P07LogP2 = N3.frac (6953460965229177309759863439494159356213499841) (13315727319910237195575871184939870799085275879361) := by simp only [q11EdgeS005G024082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P07LogP1 = N3.frac (83387414909140679690721) (3649072117663644804876769) := by simp only [q11EdgeS005G024082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P07LogY = N3.frac (-288768791439) (1910254464113) := by simp only [q11EdgeS005G024082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-288768791439 : Int) * (-288768791439 : Int) * (3649072117663644804876769 : Int) = (83387414909140679690721 : Int) * 1910254464113 * 1910254464113 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) = N3.frac (83387414909140679690721) (3649072117663644804876769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P07LogY ^ 2) = (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) := pow_two q11EdgeS005G024082P07LogY
  have hBridge10 : (q11EdgeS005G024082P07LogY ^ 2) = N3.frac (83387414909140679690721) (3649072117663644804876769) := hBridge9.trans hBridge8
  have hInt11 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13315727319910237195575871184939870799085275879361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (83387414909140679690721 : Int) * (83387414909140679690721 : Int) * (13315727319910237195575871184939870799085275879361 : Int) = (6953460965229177309759863439494159356213499841 : Int) * 3649072117663644804876769 * 3649072117663644804876769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P07LogP1 * (q11EdgeS005G024082P07LogY ^ 2)) = N3.frac (6953460965229177309759863439494159356213499841) (13315727319910237195575871184939870799085275879361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13315727319910237195575871184939870799085275879361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13315727319910237195575871184939870799085275879361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6953460965229177309759863439494159356213499841 : Int) * 13315727319910237195575871184939870799085275879361 = (6953460965229177309759863439494159356213499841 : Int) * 13315727319910237195575871184939870799085275879361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P07LogP1 * (q11EdgeS005G024082P07LogY ^ 2)) = q11EdgeS005G024082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P07LogY ^ 2) 1 q11EdgeS005G024082P07LogP1 q11EdgeS005G024082P07LogP2 q11EdgeS005G024082P07LogP1_exact hBridge19
theorem q11EdgeS005G024082P07LogP3_exact : (q11EdgeS005G024082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P07LogP3 := by
  have hBridge1 : q11EdgeS005G024082P07LogP3 = N3.frac (579831134562079241339703134583101571722186672063390533096276862675361) (48590049289496498752246278886749670309911118627821697748124656737715464609) := by simp only [q11EdgeS005G024082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P07LogP2 = N3.frac (6953460965229177309759863439494159356213499841) (13315727319910237195575871184939870799085275879361) := by simp only [q11EdgeS005G024082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P07LogY = N3.frac (-288768791439) (1910254464113) := by simp only [q11EdgeS005G024082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-288768791439 : Int) * (-288768791439 : Int) * (3649072117663644804876769 : Int) = (83387414909140679690721 : Int) * 1910254464113 * 1910254464113 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) = N3.frac (83387414909140679690721) (3649072117663644804876769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P07LogY ^ 2) = (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) := pow_two q11EdgeS005G024082P07LogY
  have hBridge10 : (q11EdgeS005G024082P07LogY ^ 2) = N3.frac (83387414909140679690721) (3649072117663644804876769) := hBridge9.trans hBridge8
  have hInt11 : (13315727319910237195575871184939870799085275879361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (48590049289496498752246278886749670309911118627821697748124656737715464609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6953460965229177309759863439494159356213499841 : Int) * (83387414909140679690721 : Int) * (48590049289496498752246278886749670309911118627821697748124656737715464609 : Int) = (579831134562079241339703134583101571722186672063390533096276862675361 : Int) * 13315727319910237195575871184939870799085275879361 * 3649072117663644804876769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P07LogP2 * (q11EdgeS005G024082P07LogY ^ 2)) = N3.frac (579831134562079241339703134583101571722186672063390533096276862675361) (48590049289496498752246278886749670309911118627821697748124656737715464609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48590049289496498752246278886749670309911118627821697748124656737715464609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (48590049289496498752246278886749670309911118627821697748124656737715464609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (579831134562079241339703134583101571722186672063390533096276862675361 : Int) * 48590049289496498752246278886749670309911118627821697748124656737715464609 = (579831134562079241339703134583101571722186672063390533096276862675361 : Int) * 48590049289496498752246278886749670309911118627821697748124656737715464609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P07LogP2 * (q11EdgeS005G024082P07LogY ^ 2)) = q11EdgeS005G024082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P07LogY ^ 2) 2 q11EdgeS005G024082P07LogP2 q11EdgeS005G024082P07LogP3 q11EdgeS005G024082P07LogP2_exact hBridge19
theorem q11EdgeS005G024082P07LogP4_exact : (q11EdgeS005G024082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P07LogP4 := by
  have hBridge1 : q11EdgeS005G024082P07LogP4 = N3.frac (48350619394965882180010370139815321255959106672482671752961641222149767021914906974107025281) (177308594058203868345627679501267304712873952576205662967415315058991715485596173334478791825768321) := by simp only [q11EdgeS005G024082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P07LogP3 = N3.frac (579831134562079241339703134583101571722186672063390533096276862675361) (48590049289496498752246278886749670309911118627821697748124656737715464609) := by simp only [q11EdgeS005G024082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P07LogY = N3.frac (-288768791439) (1910254464113) := by simp only [q11EdgeS005G024082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-288768791439 : Int) * (-288768791439 : Int) * (3649072117663644804876769 : Int) = (83387414909140679690721 : Int) * 1910254464113 * 1910254464113 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) = N3.frac (83387414909140679690721) (3649072117663644804876769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P07LogY ^ 2) = (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) := pow_two q11EdgeS005G024082P07LogY
  have hBridge10 : (q11EdgeS005G024082P07LogY ^ 2) = N3.frac (83387414909140679690721) (3649072117663644804876769) := hBridge9.trans hBridge8
  have hInt11 : (48590049289496498752246278886749670309911118627821697748124656737715464609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (177308594058203868345627679501267304712873952576205662967415315058991715485596173334478791825768321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (579831134562079241339703134583101571722186672063390533096276862675361 : Int) * (83387414909140679690721 : Int) * (177308594058203868345627679501267304712873952576205662967415315058991715485596173334478791825768321 : Int) = (48350619394965882180010370139815321255959106672482671752961641222149767021914906974107025281 : Int) * 48590049289496498752246278886749670309911118627821697748124656737715464609 * 3649072117663644804876769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P07LogP3 * (q11EdgeS005G024082P07LogY ^ 2)) = N3.frac (48350619394965882180010370139815321255959106672482671752961641222149767021914906974107025281) (177308594058203868345627679501267304712873952576205662967415315058991715485596173334478791825768321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177308594058203868345627679501267304712873952576205662967415315058991715485596173334478791825768321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (177308594058203868345627679501267304712873952576205662967415315058991715485596173334478791825768321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (48350619394965882180010370139815321255959106672482671752961641222149767021914906974107025281 : Int) * 177308594058203868345627679501267304712873952576205662967415315058991715485596173334478791825768321 = (48350619394965882180010370139815321255959106672482671752961641222149767021914906974107025281 : Int) * 177308594058203868345627679501267304712873952576205662967415315058991715485596173334478791825768321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P07LogP3 * (q11EdgeS005G024082P07LogY ^ 2)) = q11EdgeS005G024082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P07LogY ^ 2) 3 q11EdgeS005G024082P07LogP3 q11EdgeS005G024082P07LogP4 q11EdgeS005G024082P07LogP3_exact hBridge19
theorem q11EdgeS005G024082P07LogP5_exact : (q11EdgeS005G024082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P07LogP5 := by
  have hBridge1 : q11EdgeS005G024082P07LogP5 = N3.frac (4031833160601964513426386745220875318325630969757648506981975035856438870197012237221385431220796176700684408117601) (647011846799933538388299833635580220856612024397842546411837790530524537175686675066764818649559577804672012369741149034849) := by simp only [q11EdgeS005G024082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P07LogP4 = N3.frac (48350619394965882180010370139815321255959106672482671752961641222149767021914906974107025281) (177308594058203868345627679501267304712873952576205662967415315058991715485596173334478791825768321) := by simp only [q11EdgeS005G024082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P07LogY = N3.frac (-288768791439) (1910254464113) := by simp only [q11EdgeS005G024082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-288768791439 : Int) * (-288768791439 : Int) * (3649072117663644804876769 : Int) = (83387414909140679690721 : Int) * 1910254464113 * 1910254464113 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) = N3.frac (83387414909140679690721) (3649072117663644804876769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P07LogY ^ 2) = (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) := pow_two q11EdgeS005G024082P07LogY
  have hBridge10 : (q11EdgeS005G024082P07LogY ^ 2) = N3.frac (83387414909140679690721) (3649072117663644804876769) := hBridge9.trans hBridge8
  have hInt11 : (177308594058203868345627679501267304712873952576205662967415315058991715485596173334478791825768321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (647011846799933538388299833635580220856612024397842546411837790530524537175686675066764818649559577804672012369741149034849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (48350619394965882180010370139815321255959106672482671752961641222149767021914906974107025281 : Int) * (83387414909140679690721 : Int) * (647011846799933538388299833635580220856612024397842546411837790530524537175686675066764818649559577804672012369741149034849 : Int) = (4031833160601964513426386745220875318325630969757648506981975035856438870197012237221385431220796176700684408117601 : Int) * 177308594058203868345627679501267304712873952576205662967415315058991715485596173334478791825768321 * 3649072117663644804876769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P07LogP4 * (q11EdgeS005G024082P07LogY ^ 2)) = N3.frac (4031833160601964513426386745220875318325630969757648506981975035856438870197012237221385431220796176700684408117601) (647011846799933538388299833635580220856612024397842546411837790530524537175686675066764818649559577804672012369741149034849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (647011846799933538388299833635580220856612024397842546411837790530524537175686675066764818649559577804672012369741149034849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (647011846799933538388299833635580220856612024397842546411837790530524537175686675066764818649559577804672012369741149034849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4031833160601964513426386745220875318325630969757648506981975035856438870197012237221385431220796176700684408117601 : Int) * 647011846799933538388299833635580220856612024397842546411837790530524537175686675066764818649559577804672012369741149034849 = (4031833160601964513426386745220875318325630969757648506981975035856438870197012237221385431220796176700684408117601 : Int) * 647011846799933538388299833635580220856612024397842546411837790530524537175686675066764818649559577804672012369741149034849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P07LogP4 * (q11EdgeS005G024082P07LogY ^ 2)) = q11EdgeS005G024082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P07LogY ^ 2) 4 q11EdgeS005G024082P07LogP4 q11EdgeS005G024082P07LogP5 q11EdgeS005G024082P07LogP4_exact hBridge19
theorem q11EdgeS005G024082P07LogP6_exact : (q11EdgeS005G024082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P07LogP6 := by
  have hBridge1 : q11EdgeS005G024082P07LogP6 = N3.frac (336204144607548044123652569042365044356695047409016019416283020995527471885479480702945758586886969962732126267571113801436320050476480321) (2360992889955699203208393892158995170550053293250587984763495982907440731343511796571377378105753905095715546649761530856235863200705731272731522881) := by simp only [q11EdgeS005G024082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P07LogP5 = N3.frac (4031833160601964513426386745220875318325630969757648506981975035856438870197012237221385431220796176700684408117601) (647011846799933538388299833635580220856612024397842546411837790530524537175686675066764818649559577804672012369741149034849) := by simp only [q11EdgeS005G024082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P07LogY = N3.frac (-288768791439) (1910254464113) := by simp only [q11EdgeS005G024082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-288768791439 : Int) * (-288768791439 : Int) * (3649072117663644804876769 : Int) = (83387414909140679690721 : Int) * 1910254464113 * 1910254464113 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) = N3.frac (83387414909140679690721) (3649072117663644804876769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P07LogY ^ 2) = (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) := pow_two q11EdgeS005G024082P07LogY
  have hBridge10 : (q11EdgeS005G024082P07LogY ^ 2) = N3.frac (83387414909140679690721) (3649072117663644804876769) := hBridge9.trans hBridge8
  have hInt11 : (647011846799933538388299833635580220856612024397842546411837790530524537175686675066764818649559577804672012369741149034849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2360992889955699203208393892158995170550053293250587984763495982907440731343511796571377378105753905095715546649761530856235863200705731272731522881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4031833160601964513426386745220875318325630969757648506981975035856438870197012237221385431220796176700684408117601 : Int) * (83387414909140679690721 : Int) * (2360992889955699203208393892158995170550053293250587984763495982907440731343511796571377378105753905095715546649761530856235863200705731272731522881 : Int) = (336204144607548044123652569042365044356695047409016019416283020995527471885479480702945758586886969962732126267571113801436320050476480321 : Int) * 647011846799933538388299833635580220856612024397842546411837790530524537175686675066764818649559577804672012369741149034849 * 3649072117663644804876769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P07LogP5 * (q11EdgeS005G024082P07LogY ^ 2)) = N3.frac (336204144607548044123652569042365044356695047409016019416283020995527471885479480702945758586886969962732126267571113801436320050476480321) (2360992889955699203208393892158995170550053293250587984763495982907440731343511796571377378105753905095715546649761530856235863200705731272731522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2360992889955699203208393892158995170550053293250587984763495982907440731343511796571377378105753905095715546649761530856235863200705731272731522881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2360992889955699203208393892158995170550053293250587984763495982907440731343511796571377378105753905095715546649761530856235863200705731272731522881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (336204144607548044123652569042365044356695047409016019416283020995527471885479480702945758586886969962732126267571113801436320050476480321 : Int) * 2360992889955699203208393892158995170550053293250587984763495982907440731343511796571377378105753905095715546649761530856235863200705731272731522881 = (336204144607548044123652569042365044356695047409016019416283020995527471885479480702945758586886969962732126267571113801436320050476480321 : Int) * 2360992889955699203208393892158995170550053293250587984763495982907440731343511796571377378105753905095715546649761530856235863200705731272731522881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P07LogP5 * (q11EdgeS005G024082P07LogY ^ 2)) = q11EdgeS005G024082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P07LogY ^ 2) 5 q11EdgeS005G024082P07LogP5 q11EdgeS005G024082P07LogP6 q11EdgeS005G024082P07LogP5_exact hBridge19
def q11EdgeS005G024082P07LogPositive : QI := ⟨((213567326787 : Rat) / 549755813888), ((427134653673 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G024082P07LogPositive_exact : logPos q11EdgeS005G024082P07LogArgument q11EdgeS005G024082P07LogK = q11EdgeS005G024082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G024082P07LogArgument q11EdgeS005G024082P07LogK q11EdgeS005G024082P07LogDown q11EdgeS005G024082P07LogUp q11EdgeS005G024082P07LogY q11EdgeS005G024082P07LogH0 q11EdgeS005G024082P07LogP6 q11EdgeS005G024082P07LogPositive
    q11EdgeS005G024082P07LogDown_exact q11EdgeS005G024082P07LogUp_exact q11EdgeS005G024082P07LogY_exact q11EdgeS005G024082P07LogH0_exact q11EdgeS005G024082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P07LogDown = N3.frac (810742836337) (1099511627776) := by simp only [q11EdgeS005G024082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P07LogUp = N3.frac (405371418169) (549755813888) := by simp only [q11EdgeS005G024082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P07LogY = N3.frac (-288768791439) (1910254464113) := by simp only [q11EdgeS005G024082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G024082P07LogH0 = N3.frac (251023456781921248317606052408536290581533774967540078534101212892965466646362478910774682919325517509706717813963508002660748) (249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865) := by simp only [q11EdgeS005G024082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P07LogP6 = N3.frac (336204144607548044123652569042365044356695047409016019416283020995527471885479480702945758586886969962732126267571113801436320050476480321) (2360992889955699203208393892158995170550053293250587984763495982907440731343511796571377378105753905095715546649761530856235863200705731272731522881) := by simp only [q11EdgeS005G024082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (810742836337 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G024082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1910254464113 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-288768791439 : Int) * 1 < (0 : Int) * 1910254464113 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G024082P07LogY) = N3.frac (288768791439) (1910254464113) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-288768791439) (1910254464113))
  have hInt18 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (475843548443174255689713680778120403719073791564358326078579163876507101856565397964796171051216182962451151631179336558444782307896465745 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-288768791439 : Int) * (251023456781921248317606052408536290581533774967540078534101212892965466646362478910774682919325517509706717813963508002660748 : Int) * (475843548443174255689713680778120403719073791564358326078579163876507101856565397964796171051216182962451151631179336558444782307896465745 : Int) = (-72487740237755447061149311779724719718201626688335939933087553995205682668232757440580530301852066028311241854477654244377148996283736372 : Int) * 1910254464113 * 249099561017974412279495435949698385029795629393169380368557549354251946812639369900704455180080437454798724762350342378416865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogH0) = N3.frac (-72487740237755447061149311779724719718201626688335939933087553995205682668232757440580530301852066028311241854477654244377148996283736372) (475843548443174255689713680778120403719073791564358326078579163876507101856565397964796171051216182962451151631179336558444782307896465745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (475843548443174255689713680778120403719073791564358326078579163876507101856565397964796171051216182962451151631179336558444782307896465745 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (475843548443174255689713680778120403719073791564358326078579163876507101856565397964796171051216182962451151631179336558444782307896465745 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-72487740237755447061149311779724719718201626688335939933087553995205682668232757440580530301852066028311241854477654244377148996283736372 : Int) * (475843548443174255689713680778120403719073791564358326078579163876507101856565397964796171051216182962451151631179336558444782307896465745 : Int) = (-144975480475510894122298623559449439436403253376671879866175107990411365336465514881161060603704132056622483708955308488754297992567472744 : Int) * 1 * 475843548443174255689713680778120403719073791564358326078579163876507101856565397964796171051216182962451151631179336558444782307896465745 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogH0)) = N3.frac (-144975480475510894122298623559449439436403253376671879866175107990411365336465514881161060603704132056622483708955308488754297992567472744) (475843548443174255689713680778120403719073791564358326078579163876507101856565397964796171051216182962451151631179336558444782307896465745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2360992889955699203208393892158995170550053293250587984763495982907440731343511796571377378105753905095715546649761530856235863200705731272731522881 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4510097207776927361735071564729603632111647093141992790656548627873281401932908929478950364167697905020473161537723065625021352902796103655799540690767052869553 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (288768791439 : Int) * (336204144607548044123652569042365044356695047409016019416283020995527471885479480702945758586886969962732126267571113801436320050476480321 : Int) * (4510097207776927361735071564729603632111647093141992790656548627873281401932908929478950364167697905020473161537723065625021352902796103655799540690767052869553 : Int) = (97085264515104437658715398236691259449142456068578364239030606210454330680692960255622968874306406789434850972785256470427899163295696698389636771919 : Int) * 1910254464113 * 2360992889955699203208393892158995170550053293250587984763495982907440731343511796571377378105753905095715546649761530856235863200705731272731522881 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G024082P07LogY) * q11EdgeS005G024082P07LogP6) = N3.frac (97085264515104437658715398236691259449142456068578364239030606210454330680692960255622968874306406789434850972785256470427899163295696698389636771919) (4510097207776927361735071564729603632111647093141992790656548627873281401932908929478950364167697905020473161537723065625021352902796103655799540690767052869553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1910254464113 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-288768791439 : Int) * (-288768791439 : Int) * (3649072117663644804876769 : Int) = (83387414909140679690721 : Int) * 1910254464113 * 1910254464113 := by decide +kernel
  have hBridge37 : (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) = N3.frac (83387414909140679690721) (3649072117663644804876769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G024082P07LogY ^ 2) = (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogY) := pow_two q11EdgeS005G024082P07LogY
  have hBridge39 : (q11EdgeS005G024082P07LogY ^ 2) = N3.frac (83387414909140679690721) (3649072117663644804876769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3649072117663644804876769 - (83387414909140679690721 : Int) * 1) * (3649072117663644804876769 : Int) = (3565684702754504125186048 : Int) * 1 * 3649072117663644804876769 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G024082P07LogY ^ 2)) = N3.frac (3565684702754504125186048) (3649072117663644804876769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4510097207776927361735071564729603632111647093141992790656548627873281401932908929478950364167697905020473161537723065625021352902796103655799540690767052869553 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3649072117663644804876769 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4407033926203242285913222272267804561022727868634502320858551104695483588099880864958664379346525706719344691265556594829816335308504485067205120328164207230976 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3565684702754504125186048 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (97085264515104437658715398236691259449142456068578364239030606210454330680692960255622968874306406789434850972785256470427899163295696698389636771919 : Int) * 3649072117663644804876769 * (4407033926203242285913222272267804561022727868634502320858551104695483588099880864958664379346525706719344691265556594829816335308504485067205120328164207230976 : Int) = (97085264515104437658715398236691259449142456068578364239030606210454330680692960255622968874306406789434850972785256470427899163295696698389636771919 : Int) * 4510097207776927361735071564729603632111647093141992790656548627873281401932908929478950364167697905020473161537723065625021352902796103655799540690767052869553 * (3565684702754504125186048 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G024082P07LogY) * q11EdgeS005G024082P07LogP6) / ((1 : Rat) - (q11EdgeS005G024082P07LogY ^ 2))) = N3.frac (97085264515104437658715398236691259449142456068578364239030606210454330680692960255622968874306406789434850972785256470427899163295696698389636771919) (4407033926203242285913222272267804561022727868634502320858551104695483588099880864958664379346525706719344691265556594829816335308504485067205120328164207230976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4407033926203242285913222272267804561022727868634502320858551104695483588099880864958664379346525706719344691265556594829816335308504485067205120328164207230976 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2203516963101621142956611136133902280511363934317251160429275552347741794049940432479332189673262853359672345632778297414908167654252242533602560164082103615488 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (97085264515104437658715398236691259449142456068578364239030606210454330680692960255622968874306406789434850972785256470427899163295696698389636771919 : Int) * (2203516963101621142956611136133902280511363934317251160429275552347741794049940432479332189673262853359672345632778297414908167654252242533602560164082103615488 : Int) = (97085264515104437658715398236691259449142456068578364239030606210454330680692960255622968874306406789434850972785256470427899163295696698389636771919 : Int) * 1 * 4407033926203242285913222272267804561022727868634502320858551104695483588099880864958664379346525706719344691265556594829816335308504485067205120328164207230976 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G024082P07LogY) * q11EdgeS005G024082P07LogP6) / ((1 : Rat) - (q11EdgeS005G024082P07LogY ^ 2)))) = N3.frac (97085264515104437658715398236691259449142456068578364239030606210454330680692960255622968874306406789434850972785256470427899163295696698389636771919) (2203516963101621142956611136133902280511363934317251160429275552347741794049940432479332189673262853359672345632778297414908167654252242533602560164082103615488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G024082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G024082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G024082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G024082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((405371418169 : Int) * 1099511627776 - (810742836337 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G024082P07LogUp - q11EdgeS005G024082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (810742836337 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (810742836337 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (810742836337 : Int) = (1 : Int) * 1099511627776 * (810742836337 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082P07LogUp - q11EdgeS005G024082P07LogDown) / q11EdgeS005G024082P07LogDown) = N3.frac (1) (810742836337) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (475843548443174255689713680778120403719073791564358326078579163876507101856565397964796171051216182962451151631179336558444782307896465745 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2203516963101621142956611136133902280511363934317251160429275552347741794049940432479332189673262853359672345632778297414908167654252242533602560164082103615488 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (121193432970589162862613612487364625428125016387448813823610155379125798672746723786363270432029456934781979009802806357819949220983873339348140809024515698851840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-144975480475510894122298623559449439436403253376671879866175107990411365336465514881161060603704132056622483708955308488754297992567472744 : Int) * 2203516963101621142956611136133902280511363934317251160429275552347741794049940432479332189673262853359672345632778297414908167654252242533602560164082103615488 - (97085264515104437658715398236691259449142456068578364239030606210454330680692960255622968874306406789434850972785256470427899163295696698389636771919 : Int) * 475843548443174255689713680778120403719073791564358326078579163876507101856565397964796171051216182962451151631179336558444782307896465745) * (121193432970589162862613612487364625428125016387448813823610155379125798672746723786363270432029456934781979009802806357819949220983873339348140809024515698851840 : Int) = (-36924060934340652325175333242001209083585932238840059716399342492386996550403284705077729913268288240655895149828238786864940458255212914457684707489591605960953 : Int) * 475843548443174255689713680778120403719073791564358326078579163876507101856565397964796171051216182962451151631179336558444782307896465745 * 2203516963101621142956611136133902280511363934317251160429275552347741794049940432479332189673262853359672345632778297414908167654252242533602560164082103615488 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P07LogY) * q11EdgeS005G024082P07LogP6) / ((1 : Rat) - (q11EdgeS005G024082P07LogY ^ 2))))) = N3.frac (-36924060934340652325175333242001209083585932238840059716399342492386996550403284705077729913268288240655895149828238786864940458255212914457684707489591605960953) (121193432970589162862613612487364625428125016387448813823610155379125798672746723786363270432029456934781979009802806357819949220983873339348140809024515698851840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G024082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (121193432970589162862613612487364625428125016387448813823610155379125798672746723786363270432029456934781979009802806357819949220983873339348140809024515698851840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (11557906434115330015431748627411329787075521124596482641564384019768314234995529535900427859499879544714162732105522762090678140734088262495817261602832384000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-36924060934340652325175333242001209083585932238840059716399342492386996550403284705077729913268288240655895149828238786864940458255212914457684707489591605960953 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 121193432970589162862613612487364625428125016387448813823610155379125798672746723786363270432029456934781979009802806357819949220983873339348140809024515698851840) * (11557906434115330015431748627411329787075521124596482641564384019768314234995529535900427859499879544714162732105522762090678140734088262495817261602832384000000000000000000000 : Int) = (4489977400932688062251188082039027344630120825369419229031493734333696077213944627996187745866635015282293228744577448103300092143762779265184898252210783763584736131989244503 : Int) * 121193432970589162862613612487364625428125016387448813823610155379125798672746723786363270432029456934781979009802806357819949220983873339348140809024515698851840 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P07LogY) * q11EdgeS005G024082P07LogP6) / ((1 : Rat) - (q11EdgeS005G024082P07LogY ^ 2))))) + ((q11EdgeS005G024082P07LogK : Rat) * L2.lo)) = N3.frac (4489977400932688062251188082039027344630120825369419229031493734333696077213944627996187745866635015282293228744577448103300092143762779265184898252210783763584736131989244503) (11557906434115330015431748627411329787075521124596482641564384019768314234995529535900427859499879544714162732105522762090678140734088262495817261602832384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (475843548443174255689713680778120403719073791564358326078579163876507101856565397964796171051216182962451151631179336558444782307896465745 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2203516963101621142956611136133902280511363934317251160429275552347741794049940432479332189673262853359672345632778297414908167654252242533602560164082103615488 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (121193432970589162862613612487364625428125016387448813823610155379125798672746723786363270432029456934781979009802806357819949220983873339348140809024515698851840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-144975480475510894122298623559449439436403253376671879866175107990411365336465514881161060603704132056622483708955308488754297992567472744 : Int) * 2203516963101621142956611136133902280511363934317251160429275552347741794049940432479332189673262853359672345632778297414908167654252242533602560164082103615488 + (97085264515104437658715398236691259449142456068578364239030606210454330680692960255622968874306406789434850972785256470427899163295696698389636771919 : Int) * 475843548443174255689713680778120403719073791564358326078579163876507101856565397964796171051216182962451151631179336558444782307896465745) * (121193432970589162862613612487364625428125016387448813823610155379125798672746723786363270432029456934781979009802806357819949220983873339348140809024515698851840 : Int) = (-36924060923661273228513845099542515277549893699434389548855722426093629867253308330201504285149761664482190402990405179858562246508144006495158070666731561049863 : Int) * 475843548443174255689713680778120403719073791564358326078579163876507101856565397964796171051216182962451151631179336558444782307896465745 * 2203516963101621142956611136133902280511363934317251160429275552347741794049940432479332189673262853359672345632778297414908167654252242533602560164082103615488 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P07LogY) * q11EdgeS005G024082P07LogP6) / ((1 : Rat) - (q11EdgeS005G024082P07LogY ^ 2))))) = N3.frac (-36924060923661273228513845099542515277549893699434389548855722426093629867253308330201504285149761664482190402990405179858562246508144006495158070666731561049863) (121193432970589162862613612487364625428125016387448813823610155379125798672746723786363270432029456934781979009802806357819949220983873339348140809024515698851840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (121193432970589162862613612487364625428125016387448813823610155379125798672746723786363270432029456934781979009802806357819949220983873339348140809024515698851840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (810742836337 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (17313347567227023266087658926766375061160716626778401974801450768446542667535246255194752918861350990683139858543258051117135602997696191335448687003502242693120 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-36924060923661273228513845099542515277549893699434389548855722426093629867253308330201504285149761664482190402990405179858562246508144006495158070666731561049863 : Int) * 810742836337 + (1 : Int) * 121193432970589162862613612487364625428125016387448813823610155379125798672746723786363270432029456934781979009802806357819949220983873339348140809024515698851840) * (17313347567227023266087658926766375061160716626778401974801450768446542667535246255194752918861350990683139858543258051117135602997696191335448687003502242693120 : Int) = (-5274865846215969827970734506607713842967057156760876992335226152275759484409283419342764430434093695922901696982567347995432002973247047117497307684236656699649 : Int) * 121193432970589162862613612487364625428125016387448813823610155379125798672746723786363270432029456934781979009802806357819949220983873339348140809024515698851840 * 810742836337 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P07LogY) * q11EdgeS005G024082P07LogP6) / ((1 : Rat) - (q11EdgeS005G024082P07LogY ^ 2))))) + ((q11EdgeS005G024082P07LogUp - q11EdgeS005G024082P07LogDown) / q11EdgeS005G024082P07LogDown)) = N3.frac (-5274865846215969827970734506607713842967057156760876992335226152275759484409283419342764430434093695922901696982567347995432002973247047117497307684236656699649) (17313347567227023266087658926766375061160716626778401974801450768446542667535246255194752918861350990683139858543258051117135602997696191335448687003502242693120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G024082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17313347567227023266087658926766375061160716626778401974801450768446542667535246255194752918861350990683139858543258051117135602997696191335448687003502242693120 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1651129490587904287918821232487332826725074446370926091652054859966902033570789933700061122785697077816308961729360394584382591533441180356545323086118912000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-5274865846215969827970734506607713842967057156760876992335226152275759484409283419342764430434093695922901696982567347995432002973247047117497307684236656699649 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 17313347567227023266087658926766375061160716626778401974801450768446542667535246255194752918861350990683139858543258051117135602997696191335448687003502242693120) * (1651129490587904287918821232487332826725074446370926091652054859966902033570789933700061122785697077816308961729360394584382591533441180356545323086118912000000000000000000000 : Int) = (641425343137915566378081227327610461574389341896968933793342592819364083861879661389961383233763910986061172316728826659820534714966752070028151125472213613777220910649872591 : Int) * 17313347567227023266087658926766375061160716626778401974801450768446542667535246255194752918861350990683139858543258051117135602997696191335448687003502242693120 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P07LogY) * q11EdgeS005G024082P07LogP6) / ((1 : Rat) - (q11EdgeS005G024082P07LogY ^ 2))))) + ((q11EdgeS005G024082P07LogUp - q11EdgeS005G024082P07LogDown) / q11EdgeS005G024082P07LogDown)) + ((q11EdgeS005G024082P07LogK : Rat) * L2.hi)) = N3.frac (641425343137915566378081227327610461574389341896968933793342592819364083861879661389961383233763910986061172316728826659820534714966752070028151125472213613777220910649872591) (1651129490587904287918821232487332826725074446370926091652054859966902033570789933700061122785697077816308961729360394584382591533441180356545323086118912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11557906434115330015431748627411329787075521124596482641564384019768314234995529535900427859499879544714162732105522762090678140734088262495817261602832384000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (427134653574 : Int) * 11557906434115330015431748627411329787075521124596482641564384019768314234995529535900427859499879544714162732105522762090678140734088262495817261602832384000000000000000000000 ≤ (4489977400932688062251188082039027344630120825369419229031493734333696077213944627996187745866635015282293228744577448103300092143762779265184898252210783763584736131989244503 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (4489977400932688062251188082039027344630120825369419229031493734333696077213944627996187745866635015282293228744577448103300092143762779265184898252210783763584736131989244503 : Int) * 1099511627776 < ((427134653574 : Int)+1) * 11557906434115330015431748627411329787075521124596482641564384019768314234995529535900427859499879544714162732105522762090678140734088262495817261602832384000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P07LogY) * q11EdgeS005G024082P07LogP6) / ((1 : Rat) - (q11EdgeS005G024082P07LogY ^ 2))))) + ((q11EdgeS005G024082P07LogK : Rat) * L2.lo))) = N3.frac (427134653574) 1099511627776 := root129_rdn_cert (427134653574 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1651129490587904287918821232487332826725074446370926091652054859966902033570789933700061122785697077816308961729360394584382591533441180356545323086118912000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((427134653673 : Int)-1) * 1651129490587904287918821232487332826725074446370926091652054859966902033570789933700061122785697077816308961729360394584382591533441180356545323086118912000000000000000000000 < (641425343137915566378081227327610461574389341896968933793342592819364083861879661389961383233763910986061172316728826659820534714966752070028151125472213613777220910649872591 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (641425343137915566378081227327610461574389341896968933793342592819364083861879661389961383233763910986061172316728826659820534714966752070028151125472213613777220910649872591 : Int) * 1099511627776 ≤ (427134653673 : Int) * 1651129490587904287918821232487332826725074446370926091652054859966902033570789933700061122785697077816308961729360394584382591533441180356545323086118912000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P07LogY) * q11EdgeS005G024082P07LogP6) / ((1 : Rat) - (q11EdgeS005G024082P07LogY ^ 2))))) + ((q11EdgeS005G024082P07LogUp - q11EdgeS005G024082P07LogDown) / q11EdgeS005G024082P07LogDown)) + ((q11EdgeS005G024082P07LogK : Rat) * L2.hi))) = N3.frac (427134653673) 1099511627776 := root129_rup_cert (427134653673 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G024082P07LogPositive.lo = N3.frac (213567326787) (549755813888) := by simp only [q11EdgeS005G024082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G024082P07LogPositive.hi = N3.frac (427134653673) (1099511627776) := by simp only [q11EdgeS005G024082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (427134653574 : Int) * 549755813888 = (213567326787 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P07LogY) * q11EdgeS005G024082P07LogP6) / ((1 : Rat) - (q11EdgeS005G024082P07LogY ^ 2))))) + ((q11EdgeS005G024082P07LogK : Rat) * L2.lo))) = q11EdgeS005G024082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (427134653673 : Int) * 1099511627776 = (427134653673 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G024082P07LogY * q11EdgeS005G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P07LogY) * q11EdgeS005G024082P07LogP6) / ((1 : Rat) - (q11EdgeS005G024082P07LogY ^ 2))))) + ((q11EdgeS005G024082P07LogUp - q11EdgeS005G024082P07LogDown) / q11EdgeS005G024082P07LogDown)) + ((q11EdgeS005G024082P07LogK : Rat) * L2.hi))) = q11EdgeS005G024082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G024082P07LogValue : QI := ⟨((213567326787 : Rat) / 549755813888), ((427134653673 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G024082P07LogValue_exact : logI q11EdgeS005G024082P07LogArgument = q11EdgeS005G024082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G024082P07LogArgument q11EdgeS005G024082P07LogK q11EdgeS005G024082P07LogPositive q11EdgeS005G024082P07LogValue q11EdgeS005G024082P07LogK_exact q11EdgeS005G024082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P07LogArgument = N3.frac (30303520432559730484201751384448182722234649) (20548484417480460480296854726129130531640625) := by simp only [q11EdgeS005G024082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (20548484417480460480296854726129130531640625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 20548484417480460480296854726129130531640625 < (30303520432559730484201751384448182722234649 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G024082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P07LogPositive.lo = N3.frac (213567326787) (549755813888) := by simp only [q11EdgeS005G024082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G024082P07LogPositive.hi = N3.frac (427134653673) (1099511627776) := by simp only [q11EdgeS005G024082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G024082P07LogValue.lo = N3.frac (213567326787) (549755813888) := by simp only [q11EdgeS005G024082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G024082P07LogValue.hi = N3.frac (427134653673) (1099511627776) := by simp only [q11EdgeS005G024082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (213567326787 : Int) * 549755813888 = (213567326787 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082P07LogPositive.lo = q11EdgeS005G024082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (427134653673 : Int) * 1099511627776 = (427134653673 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G024082P07LogPositive.hi = q11EdgeS005G024082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G024082P07AtanMagnitude : Rat := ((4182662218127651265157 : Rat) / 3578946381493750000000)
def q11EdgeS005G024082P07AtanReduced : Rat := ((3578946381493750000000 : Rat) / 4182662218127651265157)
def q11EdgeS005G024082P07AtanRatio : Rat := ((1767798871592046204529 : Rat) / 27467488016991855060628)
def q11EdgeS005G024082P07AtanDown : Rat := ((17691055455 : Rat) / 274877906944)
def q11EdgeS005G024082P07AtanUp : Rat := ((70764221821 : Rat) / 1099511627776)
def q11EdgeS005G024082P07AtanIndex : Nat := 3
theorem q11EdgeS005G024082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G024082P07AtanArgument = q11EdgeS005G024082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G024082P07AtanArgument = N3.frac (-4182662218127651265157) (3578946381493750000000) := by simp only [q11EdgeS005G024082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (3578946381493750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-4182662218127651265157 : Int) * 1 < (0 : Int) * 3578946381493750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G024082P07AtanArgument) = N3.frac (4182662218127651265157) (3578946381493750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-4182662218127651265157) (3578946381493750000000))
  have hBridge8 : q11EdgeS005G024082P07AtanMagnitude = N3.frac (4182662218127651265157) (3578946381493750000000) := by simp only [q11EdgeS005G024082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3578946381493750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3578946381493750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4182662218127651265157 : Int) * 3578946381493750000000 = (4182662218127651265157 : Int) * 3578946381493750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G024082P07AtanArgument) = q11EdgeS005G024082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G024082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082P07AtanMagnitude = q11EdgeS005G024082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G024082P07AtanMagnitude = N3.frac (4182662218127651265157) (3578946381493750000000) := by simp only [q11EdgeS005G024082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (3578946381493750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 3578946381493750000000 < (4182662218127651265157 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G024082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (3578946381493750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4182662218127651265157 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4182662218127651265157 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 3578946381493750000000 * (4182662218127651265157 : Int) = (3578946381493750000000 : Int) * 1 * (4182662218127651265157 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G024082P07AtanMagnitude) = N3.frac (3578946381493750000000) (4182662218127651265157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G024082P07AtanReduced = N3.frac (3578946381493750000000) (4182662218127651265157) := by simp only [q11EdgeS005G024082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (4182662218127651265157 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4182662218127651265157 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3578946381493750000000 : Int) * 4182662218127651265157 = (3578946381493750000000 : Int) * 4182662218127651265157 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G024082P07AtanMagnitude) = q11EdgeS005G024082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G024082P07AtanIndex_exact : atIdx q11EdgeS005G024082P07AtanReduced = q11EdgeS005G024082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G024082P07AtanReduced = N3.frac (3578946381493750000000) (4182662218127651265157) := by simp only [q11EdgeS005G024082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (4182662218127651265157 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 4182662218127651265157 ≤ (3578946381493750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (4182662218127651265157 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 4182662218127651265157 ≤ (3578946381493750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (4182662218127651265157 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 4182662218127651265157 ≤ (3578946381493750000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G024082P07AtanIndex]
theorem q11EdgeS005G024082P07AtanRatio_exact : (q11EdgeS005G024082P07AtanReduced - (q11EdgeS005G024082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082P07AtanReduced * ((q11EdgeS005G024082P07AtanIndex : Rat) / 4)) = q11EdgeS005G024082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G024082P07AtanReduced = N3.frac (3578946381493750000000) (4182662218127651265157) := by simp only [q11EdgeS005G024082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G024082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G024082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G024082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G024082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4182662218127651265157 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16730648872510605060628 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3578946381493750000000 : Int) * 4 - (3 : Int) * 4182662218127651265157) * (16730648872510605060628 : Int) = (1767798871592046204529 : Int) * 4182662218127651265157 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082P07AtanReduced - ((q11EdgeS005G024082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1767798871592046204529) (16730648872510605060628) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4182662218127651265157 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4182662218127651265157 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3578946381493750000000 : Int) * (3 : Int) * (4182662218127651265157 : Int) = (2684209786120312500000 : Int) * 4182662218127651265157 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P07AtanReduced * ((q11EdgeS005G024082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2684209786120312500000) (4182662218127651265157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4182662218127651265157 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4182662218127651265157 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 4182662218127651265157 + (2684209786120312500000 : Int) * 1) * (4182662218127651265157 : Int) = (6866872004247963765157 : Int) * 1 * 4182662218127651265157 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G024082P07AtanReduced * ((q11EdgeS005G024082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6866872004247963765157) (4182662218127651265157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (16730648872510605060628 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4182662218127651265157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27467488016991855060628 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6866872004247963765157 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1767798871592046204529 : Int) * 4182662218127651265157 * (27467488016991855060628 : Int) = (1767798871592046204529 : Int) * 16730648872510605060628 * (6866872004247963765157 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G024082P07AtanReduced - ((q11EdgeS005G024082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P07AtanReduced * ((q11EdgeS005G024082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1767798871592046204529) (27467488016991855060628) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G024082P07AtanRatio = N3.frac (1767798871592046204529) (27467488016991855060628) := by simp only [q11EdgeS005G024082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (27467488016991855060628 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (27467488016991855060628 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1767798871592046204529 : Int) * 27467488016991855060628 = (1767798871592046204529 : Int) * 27467488016991855060628 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082P07AtanReduced - ((q11EdgeS005G024082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P07AtanReduced * ((q11EdgeS005G024082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082P07AtanDown_exact : rdn q11EdgeS005G024082P07AtanRatio = q11EdgeS005G024082P07AtanDown := by
  have hBridge1 : q11EdgeS005G024082P07AtanRatio = N3.frac (1767798871592046204529) (27467488016991855060628) := by simp only [q11EdgeS005G024082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (27467488016991855060628 : Nat) := by decide +kernel
  have hInt3 : (70764221820 : Int) * 27467488016991855060628 ≤ (1767798871592046204529 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1767798871592046204529 : Int) * 1099511627776 < ((70764221820 : Int)+1) * 27467488016991855060628 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G024082P07AtanRatio) = N3.frac (70764221820) 1099511627776 := root129_rdn_cert (70764221820 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P07AtanDown = N3.frac (17691055455) (274877906944) := by simp only [q11EdgeS005G024082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (70764221820 : Int) * 274877906944 = (17691055455 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G024082P07AtanRatio) = q11EdgeS005G024082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G024082P07AtanUp_exact : rup q11EdgeS005G024082P07AtanRatio = q11EdgeS005G024082P07AtanUp := by
  have hBridge1 : q11EdgeS005G024082P07AtanRatio = N3.frac (1767798871592046204529) (27467488016991855060628) := by simp only [q11EdgeS005G024082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (27467488016991855060628 : Nat) := by decide +kernel
  have hInt3 : ((70764221821 : Int)-1) * 27467488016991855060628 < (1767798871592046204529 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1767798871592046204529 : Int) * 1099511627776 ≤ (70764221821 : Int) * 27467488016991855060628 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G024082P07AtanRatio) = N3.frac (70764221821) 1099511627776 := root129_rup_cert (70764221821 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P07AtanUp = N3.frac (70764221821) (1099511627776) := by simp only [q11EdgeS005G024082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (70764221821 : Int) * 1099511627776 = (70764221821 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G024082P07AtanRatio) = q11EdgeS005G024082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G024082P07AtanH0 : Rat := ((189360987919620464103959672596275279723429165614047667997752503414306238194645927554120325810556129449124787706219577 : Rat) / (77 * 2 ^ 380))
def q11EdgeS005G024082P07AtanH1 : Rat := ((2503409534667152881001962869679365368222812763188310203585552258104192888591632930856179968277 : Rat) / (231 * 2 ^ 304))
def q11EdgeS005G024082P07AtanH2 : Rat := ((33116697884974727860825855297812859707181544957848565022418892621870237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G024082P07AtanH3 : Rat := ((62597265749376575933154272285235592894292234631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G024082P07AtanH4 : Rat := ((828319739997050590297271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G024082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P07AtanP1 : Rat := ((312973443111885257025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G024082P07AtanP2 : Rat := ((97952376093308477236626684889550311850625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G024082P07AtanP3 : Rat := ((30656492406913070157243463633789974204454828329951081531890625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G024082P07AtanP4 : Rat := ((9594667982324950101245467944087581459817245299132278376308351468544188312312890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G024082P07AtanP5 : Rat := ((3002876273943604671261957889755370816562606792787271275688562364371490388457027384081800614798837890625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G024082P07AtanP6 : Rat := ((939820526695118725520192634676887621801326751179111245742266321726380311907249222636196134088564702439334667938886962890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G024082P07AtanH6_exact : hsum (-q11EdgeS005G024082P07AtanDown ^ 2) 6 0 = q11EdgeS005G024082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G024082P07AtanDown = N3.frac (17691055455) (274877906944) := by simp only [q11EdgeS005G024082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17691055455 : Int) * (17691055455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (312973443111885257025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P07AtanDown ^ 2) = (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) := pow_two q11EdgeS005G024082P07AtanDown
  have hBridge8 : (q11EdgeS005G024082P07AtanDown ^ 2) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P07AtanDown ^ 2)) = N3.frac (-312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G024082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G024082P07AtanH5_exact : hsum (-q11EdgeS005G024082P07AtanDown ^ 2) 5 1 = q11EdgeS005G024082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G024082P07AtanDown = N3.frac (17691055455) (274877906944) := by simp only [q11EdgeS005G024082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17691055455 : Int) * (17691055455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (312973443111885257025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P07AtanDown ^ 2) = (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) := pow_two q11EdgeS005G024082P07AtanDown
  have hBridge8 : (q11EdgeS005G024082P07AtanDown ^ 2) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P07AtanDown ^ 2)) = N3.frac (-312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-312973443111885257025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH6)) = q11EdgeS005G024082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P07AtanDown ^ 2) 5 0 q11EdgeS005G024082P07AtanH6 q11EdgeS005G024082P07AtanH5 q11EdgeS005G024082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5360bd4fa01c6cc4 : q11EdgeS005G024082P07AtanH4 = N3.frac (828319739997050590297271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P07AtanH4_exact : hsum (-q11EdgeS005G024082P07AtanDown ^ 2) 4 2 = q11EdgeS005G024082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G024082P07AtanDown = N3.frac (17691055455) (274877906944) := by simp only [q11EdgeS005G024082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17691055455 : Int) * (17691055455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (312973443111885257025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P07AtanDown ^ 2) = (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) := pow_two q11EdgeS005G024082P07AtanDown
  have hBridge8 : (q11EdgeS005G024082P07AtanDown ^ 2) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P07AtanDown ^ 2)) = N3.frac (-312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P07AtanH4 = N3.frac (828319739997050590297271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5360bd4fa01c6cc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-312973443111885257025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-312973443111885257025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH5) = N3.frac (-312973443111885257025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-312973443111885257025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828319739997050590297271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH5)) = N3.frac (828319739997050590297271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828319739997050590297271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828319739997050590297271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH5)) = q11EdgeS005G024082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P07AtanDown ^ 2) 4 1 q11EdgeS005G024082P07AtanH5 q11EdgeS005G024082P07AtanH4 q11EdgeS005G024082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7e545ade14d06684 : q11EdgeS005G024082P07AtanH3 = N3.frac (62597265749376575933154272285235592894292234631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P07AtanH3_exact : hsum (-q11EdgeS005G024082P07AtanDown ^ 2) 3 3 = q11EdgeS005G024082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G024082P07AtanDown = N3.frac (17691055455) (274877906944) := by simp only [q11EdgeS005G024082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17691055455 : Int) * (17691055455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (312973443111885257025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P07AtanDown ^ 2) = (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) := pow_two q11EdgeS005G024082P07AtanDown
  have hBridge8 : (q11EdgeS005G024082P07AtanDown ^ 2) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P07AtanDown ^ 2)) = N3.frac (-312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P07AtanH3 = N3.frac (62597265749376575933154272285235592894292234631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7e545ade14d06684
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P07AtanH4 = N3.frac (828319739997050590297271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5360bd4fa01c6cc4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-312973443111885257025 : Int) * (828319739997050590297271 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-28804675669379833344330052934599015221230975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH4) = N3.frac (-28804675669379833344330052934599015221230975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-28804675669379833344330052934599015221230975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62597265749376575933154272285235592894292234631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH4)) = N3.frac (62597265749376575933154272285235592894292234631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62597265749376575933154272285235592894292234631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62597265749376575933154272285235592894292234631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH4)) = q11EdgeS005G024082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P07AtanDown ^ 2) 3 2 q11EdgeS005G024082P07AtanH4 q11EdgeS005G024082P07AtanH3 q11EdgeS005G024082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ddd6aa4a65065d51 : q11EdgeS005G024082P07AtanH2 = N3.frac (33116697884974727860825855297812859707181544957848565022418892621870237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P07AtanH2_exact : hsum (-q11EdgeS005G024082P07AtanDown ^ 2) 2 4 = q11EdgeS005G024082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G024082P07AtanDown = N3.frac (17691055455) (274877906944) := by simp only [q11EdgeS005G024082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17691055455 : Int) * (17691055455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (312973443111885257025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P07AtanDown ^ 2) = (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) := pow_two q11EdgeS005G024082P07AtanDown
  have hBridge8 : (q11EdgeS005G024082P07AtanDown ^ 2) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P07AtanDown ^ 2)) = N3.frac (-312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P07AtanH2 = N3.frac (33116697884974727860825855297812859707181544957848565022418892621870237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ddd6aa4a65065d51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P07AtanH3 = N3.frac (62597265749376575933154272285235592894292234631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_7e545ade14d06684
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-312973443111885257025 : Int) * (62597265749376575933154272285235592894292234631 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-19591281790972073240781457879065056547883394144284054860151041032775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH3) = N3.frac (-19591281790972073240781457879065056547883394144284054860151041032775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-19591281790972073240781457879065056547883394144284054860151041032775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33116697884974727860825855297812859707181544957848565022418892621870237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH3)) = N3.frac (33116697884974727860825855297812859707181544957848565022418892621870237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33116697884974727860825855297812859707181544957848565022418892621870237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33116697884974727860825855297812859707181544957848565022418892621870237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH3)) = q11EdgeS005G024082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P07AtanDown ^ 2) 2 3 q11EdgeS005G024082P07AtanH3 q11EdgeS005G024082P07AtanH2 q11EdgeS005G024082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d48a2428175d6896 : q11EdgeS005G024082P07AtanH1 = N3.frac (2503409534667152881001962869679365368222812763188310203585552258104192888591632930856179968277) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P07AtanH1_exact : hsum (-q11EdgeS005G024082P07AtanDown ^ 2) 1 5 = q11EdgeS005G024082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G024082P07AtanDown = N3.frac (17691055455) (274877906944) := by simp only [q11EdgeS005G024082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17691055455 : Int) * (17691055455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (312973443111885257025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P07AtanDown ^ 2) = (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) := pow_two q11EdgeS005G024082P07AtanDown
  have hBridge8 : (q11EdgeS005G024082P07AtanDown ^ 2) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P07AtanDown ^ 2)) = N3.frac (-312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P07AtanH1 = N3.frac (2503409534667152881001962869679365368222812763188310203585552258104192888591632930856179968277) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d48a2428175d6896
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P07AtanH2 = N3.frac (33116697884974727860825855297812859707181544957848565022418892621870237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ddd6aa4a65065d51
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-312973443111885257025 : Int) * (33116697884974727860825855297812859707181544957848565022418892621870237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-2072929392311325760254072813662842064198765936041085732724258500134957572265963720588532985 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH2) = N3.frac (-2072929392311325760254072813662842064198765936041085732724258500134957572265963720588532985) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-2072929392311325760254072813662842064198765936041085732724258500134957572265963720588532985 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2503409534667152881001962869679365368222812763188310203585552258104192888591632930856179968277 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH2)) = N3.frac (2503409534667152881001962869679365368222812763188310203585552258104192888591632930856179968277) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2503409534667152881001962869679365368222812763188310203585552258104192888591632930856179968277 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2503409534667152881001962869679365368222812763188310203585552258104192888591632930856179968277 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH2)) = q11EdgeS005G024082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P07AtanDown ^ 2) 1 4 q11EdgeS005G024082P07AtanH2 q11EdgeS005G024082P07AtanH1 q11EdgeS005G024082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8275ea156dbc6b5c : q11EdgeS005G024082P07AtanH0 = N3.frac (189360987919620464103959672596275279723429165614047667997752503414306238194645927554120325810556129449124787706219577) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P07AtanH0_exact : hsum (-q11EdgeS005G024082P07AtanDown ^ 2) 0 6 = q11EdgeS005G024082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G024082P07AtanDown = N3.frac (17691055455) (274877906944) := by simp only [q11EdgeS005G024082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17691055455 : Int) * (17691055455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (312973443111885257025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P07AtanDown ^ 2) = (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) := pow_two q11EdgeS005G024082P07AtanDown
  have hBridge8 : (q11EdgeS005G024082P07AtanDown ^ 2) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P07AtanDown ^ 2)) = N3.frac (-312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P07AtanH0 = N3.frac (189360987919620464103959672596275279723429165614047667997752503414306238194645927554120325810556129449124787706219577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8275ea156dbc6b5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P07AtanH1 = N3.frac (2503409534667152881001962869679365368222812763188310203585552258104192888591632930856179968277) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d48a2428175d6896
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-312973443111885257025 : Int) * (2503409534667152881001962869679365368222812763188310203585552258104192888591632930856179968277 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-261166900527967105133207885665861713517079625067294091748658593626297830684398513310830541077527072257109497131975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH1) = N3.frac (-261166900527967105133207885665861713517079625067294091748658593626297830684398513310830541077527072257109497131975) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-261166900527967105133207885665861713517079625067294091748658593626297830684398513310830541077527072257109497131975 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189360987919620464103959672596275279723429165614047667997752503414306238194645927554120325810556129449124787706219577 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH1)) = N3.frac (189360987919620464103959672596275279723429165614047667997752503414306238194645927554120325810556129449124787706219577) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189360987919620464103959672596275279723429165614047667997752503414306238194645927554120325810556129449124787706219577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189360987919620464103959672596275279723429165614047667997752503414306238194645927554120325810556129449124787706219577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P07AtanDown ^ 2)) * q11EdgeS005G024082P07AtanH1)) = q11EdgeS005G024082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P07AtanDown ^ 2) 0 5 q11EdgeS005G024082P07AtanH1 q11EdgeS005G024082P07AtanH0 q11EdgeS005G024082P07AtanH1_exact hBridge33
theorem q11EdgeS005G024082P07AtanP0_exact : (q11EdgeS005G024082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G024082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f63dd2840cd80160 : q11EdgeS005G024082P07AtanP1 = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P07AtanP1_exact : (q11EdgeS005G024082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G024082P07AtanP1 = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f63dd2840cd80160
  have hBridge2 : q11EdgeS005G024082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P07AtanDown = N3.frac (17691055455) (274877906944) := by simp only [q11EdgeS005G024082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17691055455 : Int) * (17691055455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (312973443111885257025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P07AtanDown ^ 2) = (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) := pow_two q11EdgeS005G024082P07AtanDown
  have hBridge10 : (q11EdgeS005G024082P07AtanDown ^ 2) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (312973443111885257025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (312973443111885257025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P07AtanP0 * (q11EdgeS005G024082P07AtanDown ^ 2)) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (312973443111885257025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (312973443111885257025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P07AtanP0 * (q11EdgeS005G024082P07AtanDown ^ 2)) = q11EdgeS005G024082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P07AtanDown ^ 2) 0 q11EdgeS005G024082P07AtanP0 q11EdgeS005G024082P07AtanP1 q11EdgeS005G024082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ecc81fd85c25a381 : q11EdgeS005G024082P07AtanP2 = N3.frac (97952376093308477236626684889550311850625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P07AtanP2_exact : (q11EdgeS005G024082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G024082P07AtanP2 = N3.frac (97952376093308477236626684889550311850625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ecc81fd85c25a381
  have hBridge2 : q11EdgeS005G024082P07AtanP1 = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f63dd2840cd80160
  have hBridge3 : q11EdgeS005G024082P07AtanDown = N3.frac (17691055455) (274877906944) := by simp only [q11EdgeS005G024082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17691055455 : Int) * (17691055455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (312973443111885257025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P07AtanDown ^ 2) = (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) := pow_two q11EdgeS005G024082P07AtanDown
  have hBridge10 : (q11EdgeS005G024082P07AtanDown ^ 2) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (312973443111885257025 : Int) * (312973443111885257025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (97952376093308477236626684889550311850625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P07AtanP1 * (q11EdgeS005G024082P07AtanDown ^ 2)) = N3.frac (97952376093308477236626684889550311850625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97952376093308477236626684889550311850625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (97952376093308477236626684889550311850625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P07AtanP1 * (q11EdgeS005G024082P07AtanDown ^ 2)) = q11EdgeS005G024082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P07AtanDown ^ 2) 1 q11EdgeS005G024082P07AtanP1 q11EdgeS005G024082P07AtanP2 q11EdgeS005G024082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_de026293a8002f58 : q11EdgeS005G024082P07AtanP3 = N3.frac (30656492406913070157243463633789974204454828329951081531890625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P07AtanP3_exact : (q11EdgeS005G024082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G024082P07AtanP3 = N3.frac (30656492406913070157243463633789974204454828329951081531890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_de026293a8002f58
  have hBridge2 : q11EdgeS005G024082P07AtanP2 = N3.frac (97952376093308477236626684889550311850625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ecc81fd85c25a381
  have hBridge3 : q11EdgeS005G024082P07AtanDown = N3.frac (17691055455) (274877906944) := by simp only [q11EdgeS005G024082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17691055455 : Int) * (17691055455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (312973443111885257025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P07AtanDown ^ 2) = (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) := pow_two q11EdgeS005G024082P07AtanDown
  have hBridge10 : (q11EdgeS005G024082P07AtanDown ^ 2) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97952376093308477236626684889550311850625 : Int) * (312973443111885257025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (30656492406913070157243463633789974204454828329951081531890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P07AtanP2 * (q11EdgeS005G024082P07AtanDown ^ 2)) = N3.frac (30656492406913070157243463633789974204454828329951081531890625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30656492406913070157243463633789974204454828329951081531890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (30656492406913070157243463633789974204454828329951081531890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P07AtanP2 * (q11EdgeS005G024082P07AtanDown ^ 2)) = q11EdgeS005G024082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P07AtanDown ^ 2) 2 q11EdgeS005G024082P07AtanP2 q11EdgeS005G024082P07AtanP3 q11EdgeS005G024082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8b109825b1591e90 : q11EdgeS005G024082P07AtanP4 = N3.frac (9594667982324950101245467944087581459817245299132278376308351468544188312312890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P07AtanP4_exact : (q11EdgeS005G024082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G024082P07AtanP4 = N3.frac (9594667982324950101245467944087581459817245299132278376308351468544188312312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8b109825b1591e90
  have hBridge2 : q11EdgeS005G024082P07AtanP3 = N3.frac (30656492406913070157243463633789974204454828329951081531890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_de026293a8002f58
  have hBridge3 : q11EdgeS005G024082P07AtanDown = N3.frac (17691055455) (274877906944) := by simp only [q11EdgeS005G024082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17691055455 : Int) * (17691055455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (312973443111885257025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P07AtanDown ^ 2) = (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) := pow_two q11EdgeS005G024082P07AtanDown
  have hBridge10 : (q11EdgeS005G024082P07AtanDown ^ 2) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30656492406913070157243463633789974204454828329951081531890625 : Int) * (312973443111885257025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (9594667982324950101245467944087581459817245299132278376308351468544188312312890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P07AtanP3 * (q11EdgeS005G024082P07AtanDown ^ 2)) = N3.frac (9594667982324950101245467944087581459817245299132278376308351468544188312312890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9594667982324950101245467944087581459817245299132278376308351468544188312312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (9594667982324950101245467944087581459817245299132278376308351468544188312312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P07AtanP3 * (q11EdgeS005G024082P07AtanDown ^ 2)) = q11EdgeS005G024082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P07AtanDown ^ 2) 3 q11EdgeS005G024082P07AtanP3 q11EdgeS005G024082P07AtanP4 q11EdgeS005G024082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0304c0d29a5cf76b : q11EdgeS005G024082P07AtanP5 = N3.frac (3002876273943604671261957889755370816562606792787271275688562364371490388457027384081800614798837890625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P07AtanP5_exact : (q11EdgeS005G024082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G024082P07AtanP5 = N3.frac (3002876273943604671261957889755370816562606792787271275688562364371490388457027384081800614798837890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0304c0d29a5cf76b
  have hBridge2 : q11EdgeS005G024082P07AtanP4 = N3.frac (9594667982324950101245467944087581459817245299132278376308351468544188312312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8b109825b1591e90
  have hBridge3 : q11EdgeS005G024082P07AtanDown = N3.frac (17691055455) (274877906944) := by simp only [q11EdgeS005G024082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17691055455 : Int) * (17691055455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (312973443111885257025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P07AtanDown ^ 2) = (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) := pow_two q11EdgeS005G024082P07AtanDown
  have hBridge10 : (q11EdgeS005G024082P07AtanDown ^ 2) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9594667982324950101245467944087581459817245299132278376308351468544188312312890625 : Int) * (312973443111885257025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3002876273943604671261957889755370816562606792787271275688562364371490388457027384081800614798837890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P07AtanP4 * (q11EdgeS005G024082P07AtanDown ^ 2)) = N3.frac (3002876273943604671261957889755370816562606792787271275688562364371490388457027384081800614798837890625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3002876273943604671261957889755370816562606792787271275688562364371490388457027384081800614798837890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3002876273943604671261957889755370816562606792787271275688562364371490388457027384081800614798837890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P07AtanP4 * (q11EdgeS005G024082P07AtanDown ^ 2)) = q11EdgeS005G024082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P07AtanDown ^ 2) 4 q11EdgeS005G024082P07AtanP4 q11EdgeS005G024082P07AtanP5 q11EdgeS005G024082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_15d321dd39b9c79f : q11EdgeS005G024082P07AtanP6 = N3.frac (939820526695118725520192634676887621801326751179111245742266321726380311907249222636196134088564702439334667938886962890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P07AtanP6_exact : (q11EdgeS005G024082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G024082P07AtanP6 = N3.frac (939820526695118725520192634676887621801326751179111245742266321726380311907249222636196134088564702439334667938886962890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_15d321dd39b9c79f
  have hBridge2 : q11EdgeS005G024082P07AtanP5 = N3.frac (3002876273943604671261957889755370816562606792787271275688562364371490388457027384081800614798837890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0304c0d29a5cf76b
  have hBridge3 : q11EdgeS005G024082P07AtanDown = N3.frac (17691055455) (274877906944) := by simp only [q11EdgeS005G024082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17691055455 : Int) * (17691055455 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (312973443111885257025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P07AtanDown ^ 2) = (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanDown) := pow_two q11EdgeS005G024082P07AtanDown
  have hBridge10 : (q11EdgeS005G024082P07AtanDown ^ 2) = N3.frac (312973443111885257025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3002876273943604671261957889755370816562606792787271275688562364371490388457027384081800614798837890625 : Int) * (312973443111885257025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (939820526695118725520192634676887621801326751179111245742266321726380311907249222636196134088564702439334667938886962890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P07AtanP5 * (q11EdgeS005G024082P07AtanDown ^ 2)) = N3.frac (939820526695118725520192634676887621801326751179111245742266321726380311907249222636196134088564702439334667938886962890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (939820526695118725520192634676887621801326751179111245742266321726380311907249222636196134088564702439334667938886962890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (939820526695118725520192634676887621801326751179111245742266321726380311907249222636196134088564702439334667938886962890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P07AtanP5 * (q11EdgeS005G024082P07AtanDown ^ 2)) = q11EdgeS005G024082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P07AtanDown ^ 2) 5 q11EdgeS005G024082P07AtanP5 q11EdgeS005G024082P07AtanP6 q11EdgeS005G024082P07AtanP5_exact hBridge19
def q11EdgeS005G024082P07AtanSeries : QI := ⟨((3290540779198843552139205489842061388986139098398730213232377211379597287270825054683700095555557547506829326617988204712650640155096419496770228225005 : Rat) / (1001 * 2 ^ 494)), ((3290540779245410308640705798318813921359026062999300203275585899028598325638318326238273713302320032018169031963833855212715583450641347299897887390739 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS005G024082P07AtanShifted : QI := ⟨((17278876349695855239535366110465113845065983006600260876881057578622318016087233695921995560743484228702241846005694161705358993924924185570664343445353709302262061009 : Rat) / (477313995361328125 * 2 ^ 494)), ((17278876349718059999396691461919552114828290178280002811673264869581863794643344733943418047242390529948556300863344201000556972106514049843142541410449700782958127151 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G024082P07AtanPositive : QI := ⟨((21069051675044969367290196788897307118765373749188864221860954538904782543304072983249493305636894208695866167345016958446989191193715551565073769426115370136709421009 : Rat) / (477313995361328125 * 2 ^ 494)), ((21069051675067174127273587386401210553512562906299190511030284749427126607876200275825017241766995251572666028810735570520741339611732291990612257377733532460827224111 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G024082P07AtanValue : QI := ⟨((-59306569777 : Rat) / 68719476736), ((-474452558215 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_48dceea51c1bfcdc : q11EdgeS005G024082P07AtanSeries.lo = N3.frac (3290540779198843552139205489842061388986139098398730213232377211379597287270825054683700095555557547506829326617988204712650640155096419496770228225005) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2173b3f611cca16f : q11EdgeS005G024082P07AtanSeries.hi = N3.frac (3290540779245410308640705798318813921359026062999300203275585899028598325638318326238273713302320032018169031963833855212715583450641347299897887390739) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P07AtanSeries_exact : atser q11EdgeS005G024082P07AtanRatio = q11EdgeS005G024082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G024082P07AtanRatio q11EdgeS005G024082P07AtanDown q11EdgeS005G024082P07AtanUp q11EdgeS005G024082P07AtanH0 q11EdgeS005G024082P07AtanP6 q11EdgeS005G024082P07AtanSeries
    q11EdgeS005G024082P07AtanDown_exact q11EdgeS005G024082P07AtanUp_exact q11EdgeS005G024082P07AtanH0_exact q11EdgeS005G024082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P07AtanDown = N3.frac (17691055455) (274877906944) := by simp only [q11EdgeS005G024082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P07AtanUp = N3.frac (70764221821) (1099511627776) := by simp only [q11EdgeS005G024082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P07AtanH0 = N3.frac (189360987919620464103959672596275279723429165614047667997752503414306238194645927554120325810556129449124787706219577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8275ea156dbc6b5c
  have hBridge7 : q11EdgeS005G024082P07AtanP6 = N3.frac (939820526695118725520192634676887621801326751179111245742266321726380311907249222636196134088564702439334667938886962890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_15d321dd39b9c79f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (17691055455 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G024082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (17691055455 : Int) * (189360987919620464103959672596275279723429165614047667997752503414306238194645927554120325810556129449124787706219577 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (3349995738299590713015987452984349800032822431642496421561668353267568500253920188449855197657216310474625220525832785113642535 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanH0) = N3.frac (3349995738299590713015987452984349800032822431642496421561668353267568500253920188449855197657216310474625220525832785113642535) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17691055455 : Int) * (939820526695118725520192634676887621801326751179111245742266321726380311907249222636196134088564702439334667938886962890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (16626417055510653250986651622351374924090338547684643686040566135040265434371342814162587098417414032209843383810859811474573974609375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanP6) = N3.frac (16626417055510653250986651622351374924090338547684643686040566135040265434371342814162587098417414032209843383810859811474573974609375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (16626417055510653250986651622351374924090338547684643686040566135040265434371342814162587098417414032209843383810859811474573974609375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (16626417055510653250986651622351374924090338547684643686040566135040265434371342814162587098417414032209843383810859811474573974609375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanP6) / (13 : Rat)) = N3.frac (16626417055510653250986651622351374924090338547684643686040566135040265434371342814162587098417414032209843383810859811474573974609375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((3349995738299590713015987452984349800032822431642496421561668353267568500253920188449855197657216310474625220525832785113642535 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (16626417055510653250986651622351374924090338547684643686040566135040265434371342814162587098417414032209843383810859811474573974609375 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (3290540779198843552139205489842061388986139098398730213232377211379597287270825054683700095555557547506829326617988204712650640155096419496770228225005 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanH0) - ((q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanP6) / (13 : Rat))) = N3.frac (3290540779198843552139205489842061388986139098398730213232377211379597287270825054683700095555557547506829326617988204712650640155096419496770228225005) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((3349995738299590713015987452984349800032822431642496421561668353267568500253920188449855197657216310474625220525832785113642535 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (16626417055510653250986651622351374924090338547684643686040566135040265434371342814162587098417414032209843383810859811474573974609375 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (3290540779198846112607432038482662040930488940510468523144513554814724937518009850884576988742350928545242482899749165028531747027507386581162318068755 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanH0) + ((q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanP6) / (13 : Rat))) = N3.frac (3290540779198846112607432038482662040930488940510468523144513554814724937518009850884576988742350928545242482899749165028531747027507386581162318068755) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((70764221821 : Int) * 274877906944 - (17691055455 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G024082P07AtanUp - q11EdgeS005G024082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((3290540779198846112607432038482662040930488940510468523144513554814724937518009850884576988742350928545242482899749165028531747027507386581162318068755 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (3290540779245410308640705798318813921359026062999300203275585899028598325638318326238273713302320032018169031963833855212715583450641347299897887390739 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanH0) + ((q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P07AtanUp - q11EdgeS005G024082P07AtanDown)) = N3.frac (3290540779245410308640705798318813921359026062999300203275585899028598325638318326238273713302320032018169031963833855212715583450641347299897887390739) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G024082P07AtanSeries.lo = N3.frac (3290540779198843552139205489842061388986139098398730213232377211379597287270825054683700095555557547506829326617988204712650640155096419496770228225005) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_48dceea51c1bfcdc
  have hBridge52 : q11EdgeS005G024082P07AtanSeries.hi = N3.frac (3290540779245410308640705798318813921359026062999300203275585899028598325638318326238273713302320032018169031963833855212715583450641347299897887390739) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2173b3f611cca16f
  have hInt53 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (3290540779198843552139205489842061388986139098398730213232377211379597287270825054683700095555557547506829326617988204712650640155096419496770228225005 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (3290540779198843552139205489842061388986139098398730213232377211379597287270825054683700095555557547506829326617988204712650640155096419496770228225005 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanH0) - ((q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanP6) / (13 : Rat))) = q11EdgeS005G024082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (3290540779245410308640705798318813921359026062999300203275585899028598325638318326238273713302320032018169031963833855212715583450641347299897887390739 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (3290540779245410308640705798318813921359026062999300203275585899028598325638318326238273713302320032018169031963833855212715583450641347299897887390739 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanH0) + ((q11EdgeS005G024082P07AtanDown * q11EdgeS005G024082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P07AtanUp - q11EdgeS005G024082P07AtanDown)) = q11EdgeS005G024082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3b4529864bc51b96 : q11EdgeS005G024082P07AtanShifted.lo = N3.frac (17278876349695855239535366110465113845065983006600260876881057578622318016087233695921995560743484228702241846005694161705358993924924185570664343445353709302262061009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15a65ba4ab377243 : q11EdgeS005G024082P07AtanShifted.hi = N3.frac (17278876349718059999396691461919552114828290178280002811673264869581863794643344733943418047242390529948556300863344201000556972106514049843142541410449700782958127151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P07AtanShifted_exact : atanS q11EdgeS005G024082P07AtanReduced = q11EdgeS005G024082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G024082P07AtanReduced q11EdgeS005G024082P07AtanRatio q11EdgeS005G024082P07AtanIndex q11EdgeS005G024082P07AtanSeries q11EdgeS005G024082P07AtanShifted
    q11EdgeS005G024082P07AtanIndex_exact q11EdgeS005G024082P07AtanRatio_exact q11EdgeS005G024082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P07AtanSeries.lo = N3.frac (3290540779198843552139205489842061388986139098398730213232377211379597287270825054683700095555557547506829326617988204712650640155096419496770228225005) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_48dceea51c1bfcdc
  have hBridge9 : q11EdgeS005G024082P07AtanSeries.hi = N3.frac (3290540779245410308640705798318813921359026062999300203275585899028598325638318326238273713302320032018169031963833855212715583450641347299897887390739) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2173b3f611cca16f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (3290540779198843552139205489842061388986139098398730213232377211379597287270825054683700095555557547506829326617988204712650640155096419496770228225005 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (17278876349695855239535366110465113845065983006600260876881057578622318016087233695921995560743484228702241846005694161705358993924924185570664343445353709302262061009 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G024082P07AtanSeries.lo) = N3.frac (17278876349695855239535366110465113845065983006600260876881057578622318016087233695921995560743484228702241846005694161705358993924924185570664343445353709302262061009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (3290540779245410308640705798318813921359026062999300203275585899028598325638318326238273713302320032018169031963833855212715583450641347299897887390739 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (17278876349718059999396691461919552114828290178280002811673264869581863794643344733943418047242390529948556300863344201000556972106514049843142541410449700782958127151 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G024082P07AtanSeries.hi) = N3.frac (17278876349718059999396691461919552114828290178280002811673264869581863794643344733943418047242390529948556300863344201000556972106514049843142541410449700782958127151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G024082P07AtanShifted.lo = N3.frac (17278876349695855239535366110465113845065983006600260876881057578622318016087233695921995560743484228702241846005694161705358993924924185570664343445353709302262061009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3b4529864bc51b96
  have hBridge21 : q11EdgeS005G024082P07AtanShifted.hi = N3.frac (17278876349718059999396691461919552114828290178280002811673264869581863794643344733943418047242390529948556300863344201000556972106514049843142541410449700782958127151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_15a65ba4ab377243
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (17278876349695855239535366110465113845065983006600260876881057578622318016087233695921995560743484228702241846005694161705358993924924185570664343445353709302262061009 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (17278876349695855239535366110465113845065983006600260876881057578622318016087233695921995560743484228702241846005694161705358993924924185570664343445353709302262061009 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G024082P07AtanSeries.lo) = q11EdgeS005G024082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (17278876349718059999396691461919552114828290178280002811673264869581863794643344733943418047242390529948556300863344201000556972106514049843142541410449700782958127151 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (17278876349718059999396691461919552114828290178280002811673264869581863794643344733943418047242390529948556300863344201000556972106514049843142541410449700782958127151 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G024082P07AtanSeries.hi) = q11EdgeS005G024082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G024082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_96f9ecff41ef0ea6 : q11EdgeS005G024082P07AtanPositive.lo = N3.frac (21069051675044969367290196788897307118765373749188864221860954538904782543304072983249493305636894208695866167345016958446989191193715551565073769426115370136709421009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d51c9c3b1634b894 : q11EdgeS005G024082P07AtanPositive.hi = N3.frac (21069051675067174127273587386401210553512562906299190511030284749427126607876200275825017241766995251572666028810735570520741339611732291990612257377733532460827224111) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G024082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P07AtanPositive_exact : atanP q11EdgeS005G024082P07AtanMagnitude = q11EdgeS005G024082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082P07AtanMagnitude q11EdgeS005G024082P07AtanReduced q11EdgeS005G024082P07AtanShifted q11EdgeS005G024082P07AtanPositive
    q11EdgeS005G024082P07AtanReduced_exact q11EdgeS005G024082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P07AtanMagnitude = N3.frac (4182662218127651265157) (3578946381493750000000) := by simp only [q11EdgeS005G024082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3578946381493750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 3578946381493750000000 < (4182662218127651265157 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G024082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G024082P07AtanShifted.lo = N3.frac (17278876349695855239535366110465113845065983006600260876881057578622318016087233695921995560743484228702241846005694161705358993924924185570664343445353709302262061009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3b4529864bc51b96
  have hBridge24 : q11EdgeS005G024082P07AtanShifted.hi = N3.frac (17278876349718059999396691461919552114828290178280002811673264869581863794643344733943418047242390529948556300863344201000556972106514049843142541410449700782958127151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_15a65ba4ab377243
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (17278876349718059999396691461919552114828290178280002811673264869581863794643344733943418047242390529948556300863344201000556972106514049843142541410449700782958127151 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (21069051675044969367290196788897307118765373749188864221860954538904782543304072983249493305636894208695866167345016958446989191193715551565073769426115370136709421009 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082P07AtanShifted.hi) = N3.frac (21069051675044969367290196788897307118765373749188864221860954538904782543304072983249493305636894208695866167345016958446989191193715551565073769426115370136709421009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (17278876349695855239535366110465113845065983006600260876881057578622318016087233695921995560743484228702241846005694161705358993924924185570664343445353709302262061009 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (21069051675067174127273587386401210553512562906299190511030284749427126607876200275825017241766995251572666028810735570520741339611732291990612257377733532460827224111 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082P07AtanShifted.lo) = N3.frac (21069051675067174127273587386401210553512562906299190511030284749427126607876200275825017241766995251572666028810735570520741339611732291990612257377733532460827224111) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G024082P07AtanPositive.lo = N3.frac (21069051675044969367290196788897307118765373749188864221860954538904782543304072983249493305636894208695866167345016958446989191193715551565073769426115370136709421009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_96f9ecff41ef0ea6
  have hBridge46 : q11EdgeS005G024082P07AtanPositive.hi = N3.frac (21069051675067174127273587386401210553512562906299190511030284749427126607876200275825017241766995251572666028810735570520741339611732291990612257377733532460827224111) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d51c9c3b1634b894
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (21069051675044969367290196788897307118765373749188864221860954538904782543304072983249493305636894208695866167345016958446989191193715551565073769426115370136709421009 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (21069051675044969367290196788897307118765373749188864221860954538904782543304072983249493305636894208695866167345016958446989191193715551565073769426115370136709421009 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082P07AtanShifted.hi) = q11EdgeS005G024082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (21069051675067174127273587386401210553512562906299190511030284749427126607876200275825017241766995251572666028810735570520741339611732291990612257377733532460827224111 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (21069051675067174127273587386401210553512562906299190511030284749427126607876200275825017241766995251572666028810735570520741339611732291990612257377733532460827224111 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082P07AtanShifted.lo) = q11EdgeS005G024082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G024082P07AtanValue_exact : atanI q11EdgeS005G024082P07AtanArgument = q11EdgeS005G024082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G024082P07AtanArgument q11EdgeS005G024082P07AtanMagnitude q11EdgeS005G024082P07AtanPositive q11EdgeS005G024082P07AtanValue
    q11EdgeS005G024082P07AtanMagnitude_exact q11EdgeS005G024082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P07AtanArgument = N3.frac (-4182662218127651265157) (3578946381493750000000) := by simp only [q11EdgeS005G024082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (3578946381493750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-4182662218127651265157 : Int) * 1 < (0 : Int) * 3578946381493750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P07AtanPositive.lo = N3.frac (21069051675044969367290196788897307118765373749188864221860954538904782543304072983249493305636894208695866167345016958446989191193715551565073769426115370136709421009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_96f9ecff41ef0ea6
  have hBridge10 : q11EdgeS005G024082P07AtanPositive.hi = N3.frac (21069051675067174127273587386401210553512562906299190511030284749427126607876200275825017241766995251572666028810735570520741339611732291990612257377733532460827224111) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d51c9c3b1634b894
  have hBridge11 : (-q11EdgeS005G024082P07AtanPositive.hi) = N3.frac (-21069051675067174127273587386401210553512562906299190511030284749427126607876200275825017241766995251572666028810735570520741339611732291990612257377733532460827224111) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (21069051675067174127273587386401210553512562906299190511030284749427126607876200275825017241766995251572666028810735570520741339611732291990612257377733532460827224111) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-948905116432 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (-21069051675067174127273587386401210553512562906299190511030284749427126607876200275825017241766995251572666028810735570520741339611732291990612257377733532460827224111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23926023438491716844618386494766569411955302697546621217429000969363725666237566782739565045677482877449196167579394268550246791558379841445883770417323862218835492864 rfl
  have hInt14 : (-21069051675067174127273587386401210553512562906299190511030284749427126607876200275825017241766995251572666028810735570520741339611732291990612257377733532460827224111 : Int) * 1099511627776 < ((-948905116432 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 487025771401316152358010591350301463469281215013035985774249941456564260001381543357516275936231678261637879705980962061811205746054327238463621582676137781164507135 rfl
  have hBridge15 : (rdn (-q11EdgeS005G024082P07AtanPositive.hi)) = N3.frac (-948905116432) 1099511627776 := root129_rdn_cert (-948905116432 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G024082P07AtanPositive.lo) = N3.frac (-21069051675044969367290196788897307118765373749188864221860954538904782543304072983249493305636894208695866167345016958446989191193715551565073769426115370136709421009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (21069051675044969367290196788897307118765373749188864221860954538904782543304072983249493305636894208695866167345016958446989191193715551565073769426115370136709421009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-948905116430 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (-21069051675044969367290196788897307118765373749188864221860954538904782543304072983249493305636894208695866167345016958446989191193715551565073769426115370136709421009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23927366022311866432772097461449047711482981408042902681301035715375168158788740887100539488889153827681930503084730709008918345155431481782985968613884854079917654015 rfl
  have hInt19 : (-21069051675044969367290196788897307118765373749188864221860954538904782543304072983249493305636894208695866167345016958446989191193715551565073769426115370136709421009 : Int) * 1099511627776 ≤ (-948905116430 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 485683187581166564204299624667823163941602504516754521902215195445121767450207438996541832724560728028903544200644521603139652149002686901361423386115145920082345984 rfl
  have hBridge20 : (rup (-q11EdgeS005G024082P07AtanPositive.lo)) = N3.frac (-948905116430) 1099511627776 := root129_rup_cert (-948905116430 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G024082P07AtanValue.lo = N3.frac (-59306569777) (68719476736) := by simp only [q11EdgeS005G024082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G024082P07AtanValue.hi = N3.frac (-474452558215) (549755813888) := by simp only [q11EdgeS005G024082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-948905116432 : Int) * 68719476736 = (-59306569777 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G024082P07AtanPositive.hi)) = q11EdgeS005G024082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-948905116430 : Int) * 549755813888 = (-474452558215 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G024082P07AtanPositive.lo)) = q11EdgeS005G024082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G024082P07 : EV := ⟨⟨((17070496577 : Rat) / 274877906944), ((17070496589 : Rat) / 274877906944)⟩, ⟨((213567326787 : Rat) / 1099511627776), ((427134653673 : Rat) / 2199023255552)⟩, ⟨((-59306569777 : Rat) / 68719476736), ((-474452558215 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G024082P07AtU_exact : edge q11EdgeS005G024082P07U q11EdgeS005G024082Y = q11EdgeS005G024082P07 := by
  refine q11Edge082_exact q11EdgeS005G024082P07U q11EdgeS005G024082Y q11EdgeS005G024082P07LogArgument q11EdgeS005G024082P07AtanArgument q11EdgeS005G024082P07LogValue q11EdgeS005G024082P07AtanValue q11EdgeS005G024082P07
    q11EdgeS005G024082P07LogArgument_exact q11EdgeS005G024082P07AtanArgument_exact q11EdgeS005G024082P07LogValue_exact q11EdgeS005G024082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P07U = N3.frac (-4182662218127651265157) (4533043615219299925625) := by simp only [q11EdgeS005G024082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (4533043615219299925625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-4182662218127651265157 : Int) * 1 < (0 : Int) * 4533043615219299925625 := by decide +kernel
  have hBridge19 : q11EdgeS005G024082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 7252869784350879881 ≤ (5726314210390000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G024082P07LogValue.lo = N3.frac (213567326787) (549755813888) := by simp only [q11EdgeS005G024082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G024082P07LogValue.hi = N3.frac (427134653673) (1099511627776) := by simp only [q11EdgeS005G024082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (213567326787 : Int) * (1099511627776 : Int) = (213567326787 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P07LogValue.lo) = N3.frac (213567326787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (427134653673 : Int) * (2199023255552 : Int) = (427134653673 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P07LogValue.hi) = N3.frac (427134653673) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G024082P07AtanValue.lo = N3.frac (-59306569777) (68719476736) := by simp only [q11EdgeS005G024082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G024082P07AtanValue.hi = N3.frac (-474452558215) (549755813888) := by simp only [q11EdgeS005G024082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((427134653673 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1771888601879 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1771888601879) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4533043615219299925625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (9968268328298752536870198968320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-4182662218127651265157 : Int) * (-1771888601879 : Int) * (9968268328298752536870198968320000 : Int) = (7411211509810320929369122237430003 : Int) * 4533043615219299925625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P07LogValue.hi) - (1 : Rat))) = N3.frac (7411211509810320929369122237430003) (9968268328298752536870198968320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3893854815741700209714921472 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5726314210390000000 : Int) * (-59306569777 : Int) * (3893854815741700209714921472 : Int) = (-2653187916277509323304921875 : Int) * 7252869784350879881 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G024082Y * q11EdgeS005G024082P07AtanValue.lo) = N3.frac (-2653187916277509323304921875) (3893854815741700209714921472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9968268328298752536870198968320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3893854815741700209714921472 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9968268328298752536870198968320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((7411211509810320929369122237430003 : Int) * 3893854815741700209714921472 + (-2653187916277509323304921875 : Int) * 9968268328298752536870198968320000) * (9968268328298752536870198968320000 : Int) = (619050444139897061708522237430003 : Int) * 9968268328298752536870198968320000 * 3893854815741700209714921472 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P07AtanValue.lo)) = N3.frac (619050444139897061708522237430003) (9968268328298752536870198968320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((213567326787 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-885944300989 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P07LogValue.lo) - (1 : Rat)) = N3.frac (-885944300989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4533043615219299925625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4984134164149376268435099484160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-4182662218127651265157 : Int) * (-885944300989 : Int) * (4984134164149376268435099484160000 : Int) = (3705605755112202244481879856340273 : Int) * 4533043615219299925625 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P07LogValue.lo) - (1 : Rat))) = N3.frac (3705605755112202244481879856340273) (4984134164149376268435099484160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5726314210390000000 : Int) * (-474452558215 : Int) * (31150838525933601677719371776 : Int) = (-21225503330175337756670703125 : Int) * 7252869784350879881 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G024082Y * q11EdgeS005G024082P07AtanValue.hi) = N3.frac (-21225503330175337756670703125) (31150838525933601677719371776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4984134164149376268435099484160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4984134164149376268435099484160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3705605755112202244481879856340273 : Int) * 31150838525933601677719371776 + (-21225503330175337756670703125 : Int) * 4984134164149376268435099484160000) * (4984134164149376268435099484160000 : Int) = (309525222284148203414567356340273 : Int) * 4984134164149376268435099484160000 * 31150838525933601677719371776 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P07AtanValue.hi)) = N3.frac (309525222284148203414567356340273) (4984134164149376268435099484160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9968268328298752536870198968320000 : Nat) := by decide +kernel
  have hInt79 : (68281986308 : Int) * 9968268328298752536870198968320000 ≤ (619050444139897061708522237430003 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (619050444139897061708522237430003 : Int) * 1099511627776 < ((68281986308 : Int)+1) * 9968268328298752536870198968320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P07AtanValue.lo))) = N3.frac (68281986308) 1099511627776 := root129_rdn_cert (68281986308 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4984134164149376268435099484160000 : Nat) := by decide +kernel
  have hInt83 : ((68281986356 : Int)-1) * 4984134164149376268435099484160000 < (309525222284148203414567356340273 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (309525222284148203414567356340273 : Int) * 1099511627776 ≤ (68281986356 : Int) * 4984134164149376268435099484160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P07AtanValue.hi))) = N3.frac (68281986356) 1099511627776 := root129_rup_cert (68281986356 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G024082P07.g.lo = N3.frac (17070496577) (274877906944) := by simp only [q11EdgeS005G024082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (68281986308 : Int) * 274877906944 = (17070496577 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P07AtanValue.lo))) = q11EdgeS005G024082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G024082P07.g.hi = N3.frac (17070496589) (274877906944) := by simp only [q11EdgeS005G024082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (68281986356 : Int) * 274877906944 = (17070496589 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P07AtanValue.hi))) = q11EdgeS005G024082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G024082P07.l.lo = N3.frac (213567326787) (1099511627776) := by simp only [q11EdgeS005G024082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (213567326787 : Int) * 1099511627776 = (213567326787 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P07LogValue.lo) = q11EdgeS005G024082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G024082P07.l.hi = N3.frac (427134653673) (2199023255552) := by simp only [q11EdgeS005G024082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (427134653673 : Int) * 2199023255552 = (427134653673 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P07LogValue.hi) = q11EdgeS005G024082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G024082P07.a.lo = N3.frac (-59306569777) (68719476736) := by simp only [q11EdgeS005G024082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-59306569777 : Int) * 68719476736 = (-59306569777 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G024082P07AtanValue.lo = q11EdgeS005G024082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G024082P07.a.hi = N3.frac (-474452558215) (549755813888) := by simp only [q11EdgeS005G024082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-474452558215 : Int) * 549755813888 = (-474452558215 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G024082P07AtanValue.hi = q11EdgeS005G024082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G024082P07_exact : edge (q11EdgeS005G024082X - pinnedEdge 7) q11EdgeS005G024082Y = q11EdgeS005G024082P07 := by
  rw [q11EdgeS005G024082P07U_exact]
  exact q11EdgeS005G024082P07AtU_exact

end Li2Lean.P0.Q11Data
end
