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

def q11EdgeS005G024082P05U : Rat := ((-12197605257291305135003 : Rat) / 18132174460877199702500)
def q11EdgeS005G024082P05LogArgument : Rat := ((353723289238415793540992858703221116055810009 : Rat) / 328775750679687367684749675618066088506250000)
def q11EdgeS005G024082P05AtanArgument : Rat := ((-12197605257291305135003 : Rat) / 14315785525975000000000)
theorem q11EdgeS005G024082P05U_exact : q11EdgeS005G024082X - pinnedEdge 5 = q11EdgeS005G024082P05U := by
  have hBridge1 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (18132174460877199702500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7336094791952489209369 : Int) * 32 - (28 : Int) * 36264348921754399405000) * (18132174460877199702500 : Int) = (-12197605257291305135003 : Int) * 36264348921754399405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082X - pinnedEdge 5) = N3.frac (-12197605257291305135003) (18132174460877199702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G024082P05U = N3.frac (-12197605257291305135003) (18132174460877199702500) := by simp only [q11EdgeS005G024082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (18132174460877199702500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (18132174460877199702500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-12197605257291305135003 : Int) * 18132174460877199702500 = (-12197605257291305135003 : Int) * 18132174460877199702500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G024082X - pinnedEdge 5) = q11EdgeS005G024082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G024082P05LogArgument_exact : q11EdgeS005G024082P05U ^ 2 + q11EdgeS005G024082Y ^ 2 = q11EdgeS005G024082P05LogArgument := by
  have hBridge1 : q11EdgeS005G024082P05U = N3.frac (-12197605257291305135003) (18132174460877199702500) := by simp only [q11EdgeS005G024082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (18132174460877199702500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (18132174460877199702500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (328775750679687367684749675618066088506250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-12197605257291305135003 : Int) * (-12197605257291305135003 : Int) * (328775750679687367684749675618066088506250000 : Int) = (148781574012700486141292233703221116055810009 : Int) * 18132174460877199702500 * 18132174460877199702500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P05U * q11EdgeS005G024082P05U) = N3.frac (148781574012700486141292233703221116055810009) (328775750679687367684749675618066088506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P05U ^ 2) = (q11EdgeS005G024082P05U * q11EdgeS005G024082P05U) := pow_two q11EdgeS005G024082P05U
  have hBridge8 : (q11EdgeS005G024082P05U ^ 2) = N3.frac (148781574012700486141292233703221116055810009) (328775750679687367684749675618066088506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((148781574012700486141292233703221116055810009 : Int) * 52604120108749978829559948098890574161 + (32790674436114449183952100000000000000 : Int) * 328775750679687367684749675618066088506250000) * (328775750679687367684749675618066088506250000 : Int) = (353723289238415793540992858703221116055810009 : Int) * 328775750679687367684749675618066088506250000 * 52604120108749978829559948098890574161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G024082P05U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = N3.frac (353723289238415793540992858703221116055810009) (328775750679687367684749675618066088506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082P05LogArgument = N3.frac (353723289238415793540992858703221116055810009) (328775750679687367684749675618066088506250000) := by simp only [q11EdgeS005G024082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (328775750679687367684749675618066088506250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (328775750679687367684749675618066088506250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (353723289238415793540992858703221116055810009 : Int) * 328775750679687367684749675618066088506250000 = (353723289238415793540992858703221116055810009 : Int) * 328775750679687367684749675618066088506250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G024082P05U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = q11EdgeS005G024082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G024082P05AtanArgument_exact : q11EdgeS005G024082P05U / q11EdgeS005G024082Y = q11EdgeS005G024082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G024082P05U = N3.frac (-12197605257291305135003) (18132174460877199702500) := by simp only [q11EdgeS005G024082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (18132174460877199702500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5726314210390000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12197605257291305135003 : Int) * 7252869784350879881 * (14315785525975000000000 : Int) = (-12197605257291305135003 : Int) * 18132174460877199702500 * (5726314210390000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P05U / q11EdgeS005G024082Y) = N3.frac (-12197605257291305135003) (14315785525975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G024082P05AtanArgument = N3.frac (-12197605257291305135003) (14315785525975000000000) := by simp only [q11EdgeS005G024082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-12197605257291305135003 : Int) * 14315785525975000000000 = (-12197605257291305135003 : Int) * 14315785525975000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P05U / q11EdgeS005G024082Y) = q11EdgeS005G024082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G024082P05LogK : Int := 0
def q11EdgeS005G024082P05LogDown : Rat := ((1182942685793 : Rat) / 1099511627776)
def q11EdgeS005G024082P05LogUp : Rat := ((591471342897 : Rat) / 549755813888)
def q11EdgeS005G024082P05LogY : Rat := ((83431058017 : Rat) / 2282454313569)
theorem q11EdgeS005G024082P05LogK_exact : logRed q11EdgeS005G024082P05LogArgument = q11EdgeS005G024082P05LogK := by
  have hBridge1 : q11EdgeS005G024082P05LogArgument = N3.frac (353723289238415793540992858703221116055810009) (328775750679687367684749675618066088506250000) := by simp only [q11EdgeS005G024082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (328775750679687367684749675618066088506250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (39744119226885623976467534080154256371378889 : Int) * 353723289238415793540992858703221116055810009 + (-42759907176105224040604955757822861734838422 : Int) * 328775750679687367684749675618066088506250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G024082P05LogArgument.num = (353723289238415793540992858703221116055810009 : Int) ∧ q11EdgeS005G024082P05LogArgument.den = (328775750679687367684749675618066088506250000 : Nat) := N3.canonical hInt2 (39744119226885623976467534080154256371378889) (-42759907176105224040604955757822861734838422) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 353723289238415793540992858703221116055810009 := by decide +kernel
  have hInt6 : (353723289238415793540992858703221116055810009 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 353723289238415793540992858703221116055810009 = 147 := N3.log2 hInt5 hInt6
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
  have hInt21 : (353723289238415793540992858703221116055810009 : Int) * 1 * (328775750679687367684749675618066088506250000 : Int) = (353723289238415793540992858703221116055810009 : Int) * 328775750679687367684749675618066088506250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P05LogArgument / pow2z (0 : Int)) = N3.frac (353723289238415793540992858703221116055810009) (328775750679687367684749675618066088506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (353723289238415793540992858703221116055810009 : Int) * 3 ≤ (4 : Int) * 328775750679687367684749675618066088506250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G024082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (328775750679687367684749675618066088506250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 328775750679687367684749675618066088506250000 ≤ (353723289238415793540992858703221116055810009 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G024082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 147 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G024082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G024082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 353723289238415793540992858703221116055810009 : Int) - (Nat.log2 328775750679687367684749675618066088506250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G024082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G024082P05LogDown_exact : rdn (q11EdgeS005G024082P05LogArgument / pow2z q11EdgeS005G024082P05LogK) = q11EdgeS005G024082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G024082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G024082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P05LogArgument = N3.frac (353723289238415793540992858703221116055810009) (328775750679687367684749675618066088506250000) := by simp only [q11EdgeS005G024082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (328775750679687367684749675618066088506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (328775750679687367684749675618066088506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (353723289238415793540992858703221116055810009 : Int) * 1 * (328775750679687367684749675618066088506250000 : Int) = (353723289238415793540992858703221116055810009 : Int) * 328775750679687367684749675618066088506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P05LogArgument / pow2z q11EdgeS005G024082P05LogK) = N3.frac (353723289238415793540992858703221116055810009) (328775750679687367684749675618066088506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (328775750679687367684749675618066088506250000 : Nat) := by decide +kernel
  have hInt17 : (1182942685793 : Int) * 328775750679687367684749675618066088506250000 ≤ (353723289238415793540992858703221116055810009 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (353723289238415793540992858703221116055810009 : Int) * 1099511627776 < ((1182942685793 : Int)+1) * 328775750679687367684749675618066088506250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G024082P05LogArgument / pow2z q11EdgeS005G024082P05LogK)) = N3.frac (1182942685793) 1099511627776 := root129_rdn_cert (1182942685793 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082P05LogDown = N3.frac (1182942685793) (1099511627776) := by simp only [q11EdgeS005G024082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1182942685793 : Int) * 1099511627776 = (1182942685793 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G024082P05LogArgument / pow2z q11EdgeS005G024082P05LogK)) = q11EdgeS005G024082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082P05LogUp_exact : rup (q11EdgeS005G024082P05LogArgument / pow2z q11EdgeS005G024082P05LogK) = q11EdgeS005G024082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G024082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G024082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P05LogArgument = N3.frac (353723289238415793540992858703221116055810009) (328775750679687367684749675618066088506250000) := by simp only [q11EdgeS005G024082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (328775750679687367684749675618066088506250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (328775750679687367684749675618066088506250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (353723289238415793540992858703221116055810009 : Int) * 1 * (328775750679687367684749675618066088506250000 : Int) = (353723289238415793540992858703221116055810009 : Int) * 328775750679687367684749675618066088506250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P05LogArgument / pow2z q11EdgeS005G024082P05LogK) = N3.frac (353723289238415793540992858703221116055810009) (328775750679687367684749675618066088506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (328775750679687367684749675618066088506250000 : Nat) := by decide +kernel
  have hInt17 : ((1182942685794 : Int)-1) * 328775750679687367684749675618066088506250000 < (353723289238415793540992858703221116055810009 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (353723289238415793540992858703221116055810009 : Int) * 1099511627776 ≤ (1182942685794 : Int) * 328775750679687367684749675618066088506250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G024082P05LogArgument / pow2z q11EdgeS005G024082P05LogK)) = N3.frac (1182942685794) 1099511627776 := root129_rup_cert (1182942685794 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082P05LogUp = N3.frac (591471342897) (549755813888) := by simp only [q11EdgeS005G024082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1182942685794 : Int) * 549755813888 = (591471342897 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G024082P05LogArgument / pow2z q11EdgeS005G024082P05LogK)) = q11EdgeS005G024082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082P05LogY_exact : logCoordinate q11EdgeS005G024082P05LogDown = q11EdgeS005G024082P05LogY := by
  have hBridge1 : q11EdgeS005G024082P05LogDown = N3.frac (1182942685793) (1099511627776) := by simp only [q11EdgeS005G024082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1182942685793 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (83431058017 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082P05LogDown - (1 : Rat)) = N3.frac (83431058017) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1182942685793 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2282454313569 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P05LogDown + (1 : Rat)) = N3.frac (2282454313569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (83431058017 : Int) * 1099511627776 * (2282454313569 : Int) = (83431058017 : Int) * 1099511627776 * (2282454313569 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G024082P05LogDown - (1 : Rat)) / (q11EdgeS005G024082P05LogDown + (1 : Rat))) = N3.frac (83431058017) (2282454313569) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G024082P05LogDown = ((q11EdgeS005G024082P05LogDown - (1 : Rat)) / (q11EdgeS005G024082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G024082P05LogDown = N3.frac (83431058017) (2282454313569) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G024082P05LogY = N3.frac (83431058017) (2282454313569) := by simp only [q11EdgeS005G024082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (83431058017 : Int) * 2282454313569 = (83431058017 : Int) * 2282454313569 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G024082P05LogDown = q11EdgeS005G024082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G024082P05LogH0 : Rat := ((1478002607889390187494293214766529829263150269365475516388899422971607516514411499089667787580875796964933211092606540786900492 : Rat) / 1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385)
def q11EdgeS005G024082P05LogH1 : Rat := ((94602928492807704092556429090016927773355339338665808601768429675410170696661036939399963747150721163 : Rat) / 283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785)
def q11EdgeS005G024082P05LogH2 : Rat := ((10897277287848669206635459586700428932825352173361724206866979730086512802912 : Rat) / 54434381073564637089271812004164825830692336481546526274930665177756722101185)
def q11EdgeS005G024082P05LogH3 : Rat := ((298849575800313589343718822601229759082741886949815 : Rat) / 2089772925889135755178409598380549633913322424890317)
def q11EdgeS005G024082P05LogH4 : Rat := ((6374246811311512103605108 : Rat) / 57305574628827084752695371)
def q11EdgeS005G024082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P05LogP1 : Rat := ((6960741441836019972289 : Rat) / 5209597693529734977517761)
def q11EdgeS005G024082P05LogP2 : Rat := ((48451921420093394214930357250964100327899521 : Rat) / 27139908128430334482836488290656488752121070453121)
def q11EdgeS005G024082P05LogP3 : Rat := ((337261297365426433205190683605078680534707761683414134359996373569 : Rat) / 141388002788479576855251459751077469690109964887133834480339390072095382081)
def q11EdgeS005G024082P05LogP4 : Rat := ((2347588689298905074725785243071862074422019200694383754030049870710010463910295872029441 : Rat) / 736574613219638941041170557876247878914479598176009650652197615310906901191541617644602924258640641)
def q11EdgeS005G024082P05LogP5 : Rat := ((16340957877988392820542615504126860935652278433865019520490063529949996014668302363799748330280325355012160449 : Rat) / 3837257406141587665715104095027586248771085107152931496924802227575030941662744767047644527604208322419212209678478293924801)
def q11EdgeS005G024082P05LogP6 : Rat := ((113745182700610594775269432254998631399742568905239393604968679780332228897095141322557821007663354641422313919194637474831001797761 : Rat) / 19990567332515108600438937321412915020676731286534414855819152777426786821623143030266709388406057218632474745455265261257460814406685297405375890561)
theorem q11EdgeS005G024082P05LogH6_exact : hsum (q11EdgeS005G024082P05LogY ^ 2) 6 0 = q11EdgeS005G024082P05LogH6 := by
  have hBridge1 : q11EdgeS005G024082P05LogY = N3.frac (83431058017) (2282454313569) := by simp only [q11EdgeS005G024082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (83431058017 : Int) * (83431058017 : Int) * (5209597693529734977517761 : Int) = (6960741441836019972289 : Int) * 2282454313569 * 2282454313569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) = N3.frac (6960741441836019972289) (5209597693529734977517761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P05LogY ^ 2) = (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) := pow_two q11EdgeS005G024082P05LogY
  have hBridge8 : (q11EdgeS005G024082P05LogY ^ 2) = N3.frac (6960741441836019972289) (5209597693529734977517761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G024082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G024082P05LogH5_exact : hsum (q11EdgeS005G024082P05LogY ^ 2) 5 1 = q11EdgeS005G024082P05LogH5 := by
  have hBridge1 : q11EdgeS005G024082P05LogY = N3.frac (83431058017) (2282454313569) := by simp only [q11EdgeS005G024082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (83431058017 : Int) * (83431058017 : Int) * (5209597693529734977517761 : Int) = (6960741441836019972289 : Int) * 2282454313569 * 2282454313569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) = N3.frac (6960741441836019972289) (5209597693529734977517761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P05LogY ^ 2) = (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) := pow_two q11EdgeS005G024082P05LogY
  have hBridge8 : (q11EdgeS005G024082P05LogY ^ 2) = N3.frac (6960741441836019972289) (5209597693529734977517761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6960741441836019972289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5209597693529734977517761 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH6)) = q11EdgeS005G024082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P05LogY ^ 2) 5 0 q11EdgeS005G024082P05LogH6 q11EdgeS005G024082P05LogH5 q11EdgeS005G024082P05LogH6_exact hBridge32
theorem q11EdgeS005G024082P05LogH4_exact : hsum (q11EdgeS005G024082P05LogY ^ 2) 4 2 = q11EdgeS005G024082P05LogH4 := by
  have hBridge1 : q11EdgeS005G024082P05LogY = N3.frac (83431058017) (2282454313569) := by simp only [q11EdgeS005G024082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (83431058017 : Int) * (83431058017 : Int) * (5209597693529734977517761 : Int) = (6960741441836019972289 : Int) * 2282454313569 * 2282454313569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) = N3.frac (6960741441836019972289) (5209597693529734977517761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P05LogY ^ 2) = (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) := pow_two q11EdgeS005G024082P05LogY
  have hBridge8 : (q11EdgeS005G024082P05LogY ^ 2) = N3.frac (6960741441836019972289) (5209597693529734977517761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P05LogH4 = N3.frac (6374246811311512103605108) (57305574628827084752695371) := by simp only [q11EdgeS005G024082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (57305574628827084752695371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6960741441836019972289 : Int) * (1 : Int) * (57305574628827084752695371 : Int) = (6960741441836019972289 : Int) * 5209597693529734977517761 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH5) = N3.frac (6960741441836019972289) (57305574628827084752695371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57305574628827084752695371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (57305574628827084752695371 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 57305574628827084752695371 + (6960741441836019972289 : Int) * 9) * (57305574628827084752695371 : Int) = (6374246811311512103605108 : Int) * 9 * 57305574628827084752695371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH5)) = N3.frac (6374246811311512103605108) (57305574628827084752695371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57305574628827084752695371 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (57305574628827084752695371 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6374246811311512103605108 : Int) * 57305574628827084752695371 = (6374246811311512103605108 : Int) * 57305574628827084752695371 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH5)) = q11EdgeS005G024082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P05LogY ^ 2) 4 1 q11EdgeS005G024082P05LogH5 q11EdgeS005G024082P05LogH4 q11EdgeS005G024082P05LogH5_exact hBridge32
theorem q11EdgeS005G024082P05LogH3_exact : hsum (q11EdgeS005G024082P05LogY ^ 2) 3 3 = q11EdgeS005G024082P05LogH3 := by
  have hBridge1 : q11EdgeS005G024082P05LogY = N3.frac (83431058017) (2282454313569) := by simp only [q11EdgeS005G024082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (83431058017 : Int) * (83431058017 : Int) * (5209597693529734977517761 : Int) = (6960741441836019972289 : Int) * 2282454313569 * 2282454313569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) = N3.frac (6960741441836019972289) (5209597693529734977517761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P05LogY ^ 2) = (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) := pow_two q11EdgeS005G024082P05LogY
  have hBridge8 : (q11EdgeS005G024082P05LogY ^ 2) = N3.frac (6960741441836019972289) (5209597693529734977517761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P05LogH3 = N3.frac (298849575800313589343718822601229759082741886949815) (2089772925889135755178409598380549633913322424890317) := by simp only [q11EdgeS005G024082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P05LogH4 = N3.frac (6374246811311512103605108) (57305574628827084752695371) := by simp only [q11EdgeS005G024082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (57305574628827084752695371 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (298538989412733679311201371197221376273331774984331 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6960741441836019972289 : Int) * (6374246811311512103605108 : Int) * (298538989412733679311201371197221376273331774984331 : Int) = (44369483939987147502493057715483258487158852212 : Int) * 5209597693529734977517761 * 57305574628827084752695371 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH4) = N3.frac (44369483939987147502493057715483258487158852212) (298538989412733679311201371197221376273331774984331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (298538989412733679311201371197221376273331774984331 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2089772925889135755178409598380549633913322424890317 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 298538989412733679311201371197221376273331774984331 + (44369483939987147502493057715483258487158852212 : Int) * 7) * (2089772925889135755178409598380549633913322424890317 : Int) = (298849575800313589343718822601229759082741886949815 : Int) * 7 * 298538989412733679311201371197221376273331774984331 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH4)) = N3.frac (298849575800313589343718822601229759082741886949815) (2089772925889135755178409598380549633913322424890317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2089772925889135755178409598380549633913322424890317 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2089772925889135755178409598380549633913322424890317 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (298849575800313589343718822601229759082741886949815 : Int) * 2089772925889135755178409598380549633913322424890317 = (298849575800313589343718822601229759082741886949815 : Int) * 2089772925889135755178409598380549633913322424890317 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH4)) = q11EdgeS005G024082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P05LogY ^ 2) 3 2 q11EdgeS005G024082P05LogH4 q11EdgeS005G024082P05LogH3 q11EdgeS005G024082P05LogH4_exact hBridge32
theorem q11EdgeS005G024082P05LogH2_exact : hsum (q11EdgeS005G024082P05LogY ^ 2) 2 4 = q11EdgeS005G024082P05LogH2 := by
  have hBridge1 : q11EdgeS005G024082P05LogY = N3.frac (83431058017) (2282454313569) := by simp only [q11EdgeS005G024082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (83431058017 : Int) * (83431058017 : Int) * (5209597693529734977517761 : Int) = (6960741441836019972289 : Int) * 2282454313569 * 2282454313569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) = N3.frac (6960741441836019972289) (5209597693529734977517761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P05LogY ^ 2) = (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) := pow_two q11EdgeS005G024082P05LogY
  have hBridge8 : (q11EdgeS005G024082P05LogY ^ 2) = N3.frac (6960741441836019972289) (5209597693529734977517761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P05LogH2 = N3.frac (10897277287848669206635459586700428932825352173361724206866979730086512802912) (54434381073564637089271812004164825830692336481546526274930665177756722101185) := by simp only [q11EdgeS005G024082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P05LogH3 = N3.frac (298849575800313589343718822601229759082741886949815) (2089772925889135755178409598380549633913322424890317) := by simp only [q11EdgeS005G024082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2089772925889135755178409598380549633913322424890317 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10886876214712927417854362400832965166138467296309305254986133035551344420237 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6960741441836019972289 : Int) * (298849575800313589343718822601229759082741886949815 : Int) * (10886876214712927417854362400832965166138467296309305254986133035551344420237 : Int) = (2080214627148357756219437173492753337376975410483790376169338907033676535 : Int) * 5209597693529734977517761 * 2089772925889135755178409598380549633913322424890317 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH3) = N3.frac (2080214627148357756219437173492753337376975410483790376169338907033676535) (10886876214712927417854362400832965166138467296309305254986133035551344420237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10886876214712927417854362400832965166138467296309305254986133035551344420237 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (54434381073564637089271812004164825830692336481546526274930665177756722101185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10886876214712927417854362400832965166138467296309305254986133035551344420237 + (2080214627148357756219437173492753337376975410483790376169338907033676535 : Int) * 5) * (54434381073564637089271812004164825830692336481546526274930665177756722101185 : Int) = (10897277287848669206635459586700428932825352173361724206866979730086512802912 : Int) * 5 * 10886876214712927417854362400832965166138467296309305254986133035551344420237 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH3)) = N3.frac (10897277287848669206635459586700428932825352173361724206866979730086512802912) (54434381073564637089271812004164825830692336481546526274930665177756722101185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54434381073564637089271812004164825830692336481546526274930665177756722101185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (54434381073564637089271812004164825830692336481546526274930665177756722101185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10897277287848669206635459586700428932825352173361724206866979730086512802912 : Int) * 54434381073564637089271812004164825830692336481546526274930665177756722101185 = (10897277287848669206635459586700428932825352173361724206866979730086512802912 : Int) * 54434381073564637089271812004164825830692336481546526274930665177756722101185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH3)) = q11EdgeS005G024082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P05LogY ^ 2) 2 3 q11EdgeS005G024082P05LogH3 q11EdgeS005G024082P05LogH2 q11EdgeS005G024082P05LogH3_exact hBridge32
theorem q11EdgeS005G024082P05LogH1_exact : hsum (q11EdgeS005G024082P05LogY ^ 2) 1 5 = q11EdgeS005G024082P05LogH1 := by
  have hBridge1 : q11EdgeS005G024082P05LogY = N3.frac (83431058017) (2282454313569) := by simp only [q11EdgeS005G024082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (83431058017 : Int) * (83431058017 : Int) * (5209597693529734977517761 : Int) = (6960741441836019972289 : Int) * 2282454313569 * 2282454313569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) = N3.frac (6960741441836019972289) (5209597693529734977517761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P05LogY ^ 2) = (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) := pow_two q11EdgeS005G024082P05LogY
  have hBridge8 : (q11EdgeS005G024082P05LogY ^ 2) = N3.frac (6960741441836019972289) (5209597693529734977517761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P05LogH1 = N3.frac (94602928492807704092556429090016927773355339338665808601768429675410170696661036939399963747150721163) (283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785) := by simp only [q11EdgeS005G024082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P05LogH2 = N3.frac (10897277287848669206635459586700428932825352173361724206866979730086512802912) (54434381073564637089271812004164825830692336481546526274930665177756722101185) := by simp only [q11EdgeS005G024082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (54434381073564637089271812004164825830692336481546526274930665177756722101185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6960741441836019972289 : Int) * (10897277287848669206635459586700428932825352173361724206866979730086512802912 : Int) * (283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785 : Int) = (75853129620706658939540829231783312663790906077903434736402377177118377079862675009255133958505568 : Int) * 5209597693529734977517761 * 54434381073564637089271812004164825830692336481546526274930665177756722101185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH2) = N3.frac (75853129620706658939540829231783312663790906077903434736402377177118377079862675009255133958505568) (283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785 + (75853129620706658939540829231783312663790906077903434736402377177118377079862675009255133958505568 : Int) * 3) * (283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785 : Int) = (94602928492807704092556429090016927773355339338665808601768429675410170696661036939399963747150721163 : Int) * 3 * 283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH2)) = N3.frac (94602928492807704092556429090016927773355339338665808601768429675410170696661036939399963747150721163) (283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (94602928492807704092556429090016927773355339338665808601768429675410170696661036939399963747150721163 : Int) * 283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785 = (94602928492807704092556429090016927773355339338665808601768429675410170696661036939399963747150721163 : Int) * 283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH2)) = q11EdgeS005G024082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P05LogY ^ 2) 1 4 q11EdgeS005G024082P05LogH2 q11EdgeS005G024082P05LogH1 q11EdgeS005G024082P05LogH2_exact hBridge32
theorem q11EdgeS005G024082P05LogH0_exact : hsum (q11EdgeS005G024082P05LogY ^ 2) 0 6 = q11EdgeS005G024082P05LogH0 := by
  have hBridge1 : q11EdgeS005G024082P05LogY = N3.frac (83431058017) (2282454313569) := by simp only [q11EdgeS005G024082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (83431058017 : Int) * (83431058017 : Int) * (5209597693529734977517761 : Int) = (6960741441836019972289 : Int) * 2282454313569 * 2282454313569 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) = N3.frac (6960741441836019972289) (5209597693529734977517761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P05LogY ^ 2) = (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) := pow_two q11EdgeS005G024082P05LogY
  have hBridge8 : (q11EdgeS005G024082P05LogY ^ 2) = N3.frac (6960741441836019972289) (5209597693529734977517761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P05LogH0 = N3.frac (1478002607889390187494293214766529829263150269365475516388899422971607516514411499089667787580875796964933211092606540786900492) (1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385) := by simp only [q11EdgeS005G024082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P05LogH1 = N3.frac (94602928492807704092556429090016927773355339338665808601768429675410170696661036939399963747150721163) (283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785) := by simp only [q11EdgeS005G024082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6960741441836019972289 : Int) * (94602928492807704092556429090016927773355339338665808601768429675410170696661036939399963747150721163 : Int) * (1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385 : Int) = (658506524878936193978138180909123486282503111596890072850565355220603974254763776324644453255592833536510366392397625852107 : Int) * 5209597693529734977517761 * 283581226089560992300850664782355433382074645297763715501096081894699156958743522793172125839576646785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH1) = N3.frac (658506524878936193978138180909123486282503111596890072850565355220603974254763776324644453255592833536510366392397625852107) (1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385 + (658506524878936193978138180909123486282503111596890072850565355220603974254763776324644453255592833536510366392397625852107 : Int) * 1) * (1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385 : Int) = (1478002607889390187494293214766529829263150269365475516388899422971607516514411499089667787580875796964933211092606540786900492 : Int) * 1 * 1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH1)) = N3.frac (1478002607889390187494293214766529829263150269365475516388899422971607516514411499089667787580875796964933211092606540786900492) (1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1478002607889390187494293214766529829263150269365475516388899422971607516514411499089667787580875796964933211092606540786900492 : Int) * 1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385 = (1478002607889390187494293214766529829263150269365475516388899422971607516514411499089667787580875796964933211092606540786900492 : Int) * 1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P05LogY ^ 2) * q11EdgeS005G024082P05LogH1)) = q11EdgeS005G024082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P05LogY ^ 2) 0 5 q11EdgeS005G024082P05LogH1 q11EdgeS005G024082P05LogH0 q11EdgeS005G024082P05LogH1_exact hBridge32
theorem q11EdgeS005G024082P05LogP0_exact : (q11EdgeS005G024082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P05LogP0 := by
  have hBridge1 : q11EdgeS005G024082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G024082P05LogP1_exact : (q11EdgeS005G024082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P05LogP1 := by
  have hBridge1 : q11EdgeS005G024082P05LogP1 = N3.frac (6960741441836019972289) (5209597693529734977517761) := by simp only [q11EdgeS005G024082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P05LogY = N3.frac (83431058017) (2282454313569) := by simp only [q11EdgeS005G024082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (83431058017 : Int) * (83431058017 : Int) * (5209597693529734977517761 : Int) = (6960741441836019972289 : Int) * 2282454313569 * 2282454313569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) = N3.frac (6960741441836019972289) (5209597693529734977517761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P05LogY ^ 2) = (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) := pow_two q11EdgeS005G024082P05LogY
  have hBridge10 : (q11EdgeS005G024082P05LogY ^ 2) = N3.frac (6960741441836019972289) (5209597693529734977517761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (6960741441836019972289 : Int) * (5209597693529734977517761 : Int) = (6960741441836019972289 : Int) * 1 * 5209597693529734977517761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P05LogP0 * (q11EdgeS005G024082P05LogY ^ 2)) = N3.frac (6960741441836019972289) (5209597693529734977517761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6960741441836019972289 : Int) * 5209597693529734977517761 = (6960741441836019972289 : Int) * 5209597693529734977517761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P05LogP0 * (q11EdgeS005G024082P05LogY ^ 2)) = q11EdgeS005G024082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P05LogY ^ 2) 0 q11EdgeS005G024082P05LogP0 q11EdgeS005G024082P05LogP1 q11EdgeS005G024082P05LogP0_exact hBridge19
theorem q11EdgeS005G024082P05LogP2_exact : (q11EdgeS005G024082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P05LogP2 := by
  have hBridge1 : q11EdgeS005G024082P05LogP2 = N3.frac (48451921420093394214930357250964100327899521) (27139908128430334482836488290656488752121070453121) := by simp only [q11EdgeS005G024082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P05LogP1 = N3.frac (6960741441836019972289) (5209597693529734977517761) := by simp only [q11EdgeS005G024082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P05LogY = N3.frac (83431058017) (2282454313569) := by simp only [q11EdgeS005G024082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (83431058017 : Int) * (83431058017 : Int) * (5209597693529734977517761 : Int) = (6960741441836019972289 : Int) * 2282454313569 * 2282454313569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) = N3.frac (6960741441836019972289) (5209597693529734977517761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P05LogY ^ 2) = (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) := pow_two q11EdgeS005G024082P05LogY
  have hBridge10 : (q11EdgeS005G024082P05LogY ^ 2) = N3.frac (6960741441836019972289) (5209597693529734977517761) := hBridge9.trans hBridge8
  have hInt11 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (27139908128430334482836488290656488752121070453121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6960741441836019972289 : Int) * (6960741441836019972289 : Int) * (27139908128430334482836488290656488752121070453121 : Int) = (48451921420093394214930357250964100327899521 : Int) * 5209597693529734977517761 * 5209597693529734977517761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P05LogP1 * (q11EdgeS005G024082P05LogY ^ 2)) = N3.frac (48451921420093394214930357250964100327899521) (27139908128430334482836488290656488752121070453121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27139908128430334482836488290656488752121070453121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (27139908128430334482836488290656488752121070453121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (48451921420093394214930357250964100327899521 : Int) * 27139908128430334482836488290656488752121070453121 = (48451921420093394214930357250964100327899521 : Int) * 27139908128430334482836488290656488752121070453121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P05LogP1 * (q11EdgeS005G024082P05LogY ^ 2)) = q11EdgeS005G024082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P05LogY ^ 2) 1 q11EdgeS005G024082P05LogP1 q11EdgeS005G024082P05LogP2 q11EdgeS005G024082P05LogP1_exact hBridge19
theorem q11EdgeS005G024082P05LogP3_exact : (q11EdgeS005G024082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P05LogP3 := by
  have hBridge1 : q11EdgeS005G024082P05LogP3 = N3.frac (337261297365426433205190683605078680534707761683414134359996373569) (141388002788479576855251459751077469690109964887133834480339390072095382081) := by simp only [q11EdgeS005G024082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P05LogP2 = N3.frac (48451921420093394214930357250964100327899521) (27139908128430334482836488290656488752121070453121) := by simp only [q11EdgeS005G024082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P05LogY = N3.frac (83431058017) (2282454313569) := by simp only [q11EdgeS005G024082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (83431058017 : Int) * (83431058017 : Int) * (5209597693529734977517761 : Int) = (6960741441836019972289 : Int) * 2282454313569 * 2282454313569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) = N3.frac (6960741441836019972289) (5209597693529734977517761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P05LogY ^ 2) = (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) := pow_two q11EdgeS005G024082P05LogY
  have hBridge10 : (q11EdgeS005G024082P05LogY ^ 2) = N3.frac (6960741441836019972289) (5209597693529734977517761) := hBridge9.trans hBridge8
  have hInt11 : (27139908128430334482836488290656488752121070453121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (141388002788479576855251459751077469690109964887133834480339390072095382081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (48451921420093394214930357250964100327899521 : Int) * (6960741441836019972289 : Int) * (141388002788479576855251459751077469690109964887133834480339390072095382081 : Int) = (337261297365426433205190683605078680534707761683414134359996373569 : Int) * 27139908128430334482836488290656488752121070453121 * 5209597693529734977517761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P05LogP2 * (q11EdgeS005G024082P05LogY ^ 2)) = N3.frac (337261297365426433205190683605078680534707761683414134359996373569) (141388002788479576855251459751077469690109964887133834480339390072095382081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (141388002788479576855251459751077469690109964887133834480339390072095382081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (141388002788479576855251459751077469690109964887133834480339390072095382081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (337261297365426433205190683605078680534707761683414134359996373569 : Int) * 141388002788479576855251459751077469690109964887133834480339390072095382081 = (337261297365426433205190683605078680534707761683414134359996373569 : Int) * 141388002788479576855251459751077469690109964887133834480339390072095382081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P05LogP2 * (q11EdgeS005G024082P05LogY ^ 2)) = q11EdgeS005G024082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P05LogY ^ 2) 2 q11EdgeS005G024082P05LogP2 q11EdgeS005G024082P05LogP3 q11EdgeS005G024082P05LogP2_exact hBridge19
theorem q11EdgeS005G024082P05LogP4_exact : (q11EdgeS005G024082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P05LogP4 := by
  have hBridge1 : q11EdgeS005G024082P05LogP4 = N3.frac (2347588689298905074725785243071862074422019200694383754030049870710010463910295872029441) (736574613219638941041170557876247878914479598176009650652197615310906901191541617644602924258640641) := by simp only [q11EdgeS005G024082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P05LogP3 = N3.frac (337261297365426433205190683605078680534707761683414134359996373569) (141388002788479576855251459751077469690109964887133834480339390072095382081) := by simp only [q11EdgeS005G024082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P05LogY = N3.frac (83431058017) (2282454313569) := by simp only [q11EdgeS005G024082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (83431058017 : Int) * (83431058017 : Int) * (5209597693529734977517761 : Int) = (6960741441836019972289 : Int) * 2282454313569 * 2282454313569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) = N3.frac (6960741441836019972289) (5209597693529734977517761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P05LogY ^ 2) = (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) := pow_two q11EdgeS005G024082P05LogY
  have hBridge10 : (q11EdgeS005G024082P05LogY ^ 2) = N3.frac (6960741441836019972289) (5209597693529734977517761) := hBridge9.trans hBridge8
  have hInt11 : (141388002788479576855251459751077469690109964887133834480339390072095382081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (736574613219638941041170557876247878914479598176009650652197615310906901191541617644602924258640641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (337261297365426433205190683605078680534707761683414134359996373569 : Int) * (6960741441836019972289 : Int) * (736574613219638941041170557876247878914479598176009650652197615310906901191541617644602924258640641 : Int) = (2347588689298905074725785243071862074422019200694383754030049870710010463910295872029441 : Int) * 141388002788479576855251459751077469690109964887133834480339390072095382081 * 5209597693529734977517761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P05LogP3 * (q11EdgeS005G024082P05LogY ^ 2)) = N3.frac (2347588689298905074725785243071862074422019200694383754030049870710010463910295872029441) (736574613219638941041170557876247878914479598176009650652197615310906901191541617644602924258640641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (736574613219638941041170557876247878914479598176009650652197615310906901191541617644602924258640641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (736574613219638941041170557876247878914479598176009650652197615310906901191541617644602924258640641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2347588689298905074725785243071862074422019200694383754030049870710010463910295872029441 : Int) * 736574613219638941041170557876247878914479598176009650652197615310906901191541617644602924258640641 = (2347588689298905074725785243071862074422019200694383754030049870710010463910295872029441 : Int) * 736574613219638941041170557876247878914479598176009650652197615310906901191541617644602924258640641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P05LogP3 * (q11EdgeS005G024082P05LogY ^ 2)) = q11EdgeS005G024082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P05LogY ^ 2) 3 q11EdgeS005G024082P05LogP3 q11EdgeS005G024082P05LogP4 q11EdgeS005G024082P05LogP3_exact hBridge19
theorem q11EdgeS005G024082P05LogP5_exact : (q11EdgeS005G024082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P05LogP5 := by
  have hBridge1 : q11EdgeS005G024082P05LogP5 = N3.frac (16340957877988392820542615504126860935652278433865019520490063529949996014668302363799748330280325355012160449) (3837257406141587665715104095027586248771085107152931496924802227575030941662744767047644527604208322419212209678478293924801) := by simp only [q11EdgeS005G024082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P05LogP4 = N3.frac (2347588689298905074725785243071862074422019200694383754030049870710010463910295872029441) (736574613219638941041170557876247878914479598176009650652197615310906901191541617644602924258640641) := by simp only [q11EdgeS005G024082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P05LogY = N3.frac (83431058017) (2282454313569) := by simp only [q11EdgeS005G024082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (83431058017 : Int) * (83431058017 : Int) * (5209597693529734977517761 : Int) = (6960741441836019972289 : Int) * 2282454313569 * 2282454313569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) = N3.frac (6960741441836019972289) (5209597693529734977517761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P05LogY ^ 2) = (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) := pow_two q11EdgeS005G024082P05LogY
  have hBridge10 : (q11EdgeS005G024082P05LogY ^ 2) = N3.frac (6960741441836019972289) (5209597693529734977517761) := hBridge9.trans hBridge8
  have hInt11 : (736574613219638941041170557876247878914479598176009650652197615310906901191541617644602924258640641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3837257406141587665715104095027586248771085107152931496924802227575030941662744767047644527604208322419212209678478293924801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2347588689298905074725785243071862074422019200694383754030049870710010463910295872029441 : Int) * (6960741441836019972289 : Int) * (3837257406141587665715104095027586248771085107152931496924802227575030941662744767047644527604208322419212209678478293924801 : Int) = (16340957877988392820542615504126860935652278433865019520490063529949996014668302363799748330280325355012160449 : Int) * 736574613219638941041170557876247878914479598176009650652197615310906901191541617644602924258640641 * 5209597693529734977517761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P05LogP4 * (q11EdgeS005G024082P05LogY ^ 2)) = N3.frac (16340957877988392820542615504126860935652278433865019520490063529949996014668302363799748330280325355012160449) (3837257406141587665715104095027586248771085107152931496924802227575030941662744767047644527604208322419212209678478293924801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3837257406141587665715104095027586248771085107152931496924802227575030941662744767047644527604208322419212209678478293924801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3837257406141587665715104095027586248771085107152931496924802227575030941662744767047644527604208322419212209678478293924801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16340957877988392820542615504126860935652278433865019520490063529949996014668302363799748330280325355012160449 : Int) * 3837257406141587665715104095027586248771085107152931496924802227575030941662744767047644527604208322419212209678478293924801 = (16340957877988392820542615504126860935652278433865019520490063529949996014668302363799748330280325355012160449 : Int) * 3837257406141587665715104095027586248771085107152931496924802227575030941662744767047644527604208322419212209678478293924801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P05LogP4 * (q11EdgeS005G024082P05LogY ^ 2)) = q11EdgeS005G024082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P05LogY ^ 2) 4 q11EdgeS005G024082P05LogP4 q11EdgeS005G024082P05LogP5 q11EdgeS005G024082P05LogP4_exact hBridge19
theorem q11EdgeS005G024082P05LogP6_exact : (q11EdgeS005G024082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P05LogP6 := by
  have hBridge1 : q11EdgeS005G024082P05LogP6 = N3.frac (113745182700610594775269432254998631399742568905239393604968679780332228897095141322557821007663354641422313919194637474831001797761) (19990567332515108600438937321412915020676731286534414855819152777426786821623143030266709388406057218632474745455265261257460814406685297405375890561) := by simp only [q11EdgeS005G024082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P05LogP5 = N3.frac (16340957877988392820542615504126860935652278433865019520490063529949996014668302363799748330280325355012160449) (3837257406141587665715104095027586248771085107152931496924802227575030941662744767047644527604208322419212209678478293924801) := by simp only [q11EdgeS005G024082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P05LogY = N3.frac (83431058017) (2282454313569) := by simp only [q11EdgeS005G024082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (83431058017 : Int) * (83431058017 : Int) * (5209597693529734977517761 : Int) = (6960741441836019972289 : Int) * 2282454313569 * 2282454313569 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) = N3.frac (6960741441836019972289) (5209597693529734977517761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P05LogY ^ 2) = (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) := pow_two q11EdgeS005G024082P05LogY
  have hBridge10 : (q11EdgeS005G024082P05LogY ^ 2) = N3.frac (6960741441836019972289) (5209597693529734977517761) := hBridge9.trans hBridge8
  have hInt11 : (3837257406141587665715104095027586248771085107152931496924802227575030941662744767047644527604208322419212209678478293924801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19990567332515108600438937321412915020676731286534414855819152777426786821623143030266709388406057218632474745455265261257460814406685297405375890561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16340957877988392820542615504126860935652278433865019520490063529949996014668302363799748330280325355012160449 : Int) * (6960741441836019972289 : Int) * (19990567332515108600438937321412915020676731286534414855819152777426786821623143030266709388406057218632474745455265261257460814406685297405375890561 : Int) = (113745182700610594775269432254998631399742568905239393604968679780332228897095141322557821007663354641422313919194637474831001797761 : Int) * 3837257406141587665715104095027586248771085107152931496924802227575030941662744767047644527604208322419212209678478293924801 * 5209597693529734977517761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P05LogP5 * (q11EdgeS005G024082P05LogY ^ 2)) = N3.frac (113745182700610594775269432254998631399742568905239393604968679780332228897095141322557821007663354641422313919194637474831001797761) (19990567332515108600438937321412915020676731286534414855819152777426786821623143030266709388406057218632474745455265261257460814406685297405375890561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19990567332515108600438937321412915020676731286534414855819152777426786821623143030266709388406057218632474745455265261257460814406685297405375890561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19990567332515108600438937321412915020676731286534414855819152777426786821623143030266709388406057218632474745455265261257460814406685297405375890561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (113745182700610594775269432254998631399742568905239393604968679780332228897095141322557821007663354641422313919194637474831001797761 : Int) * 19990567332515108600438937321412915020676731286534414855819152777426786821623143030266709388406057218632474745455265261257460814406685297405375890561 = (113745182700610594775269432254998631399742568905239393604968679780332228897095141322557821007663354641422313919194637474831001797761 : Int) * 19990567332515108600438937321412915020676731286534414855819152777426786821623143030266709388406057218632474745455265261257460814406685297405375890561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P05LogP5 * (q11EdgeS005G024082P05LogY ^ 2)) = q11EdgeS005G024082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P05LogY ^ 2) 5 q11EdgeS005G024082P05LogP5 q11EdgeS005G024082P05LogP6 q11EdgeS005G024082P05LogP5_exact hBridge19
def q11EdgeS005G024082P05LogPositive : QI := ⟨((40208606505 : Rat) / 549755813888), ((20104303253 : Rat) / 274877906944)⟩
theorem q11EdgeS005G024082P05LogPositive_exact : logPos q11EdgeS005G024082P05LogArgument q11EdgeS005G024082P05LogK = q11EdgeS005G024082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G024082P05LogArgument q11EdgeS005G024082P05LogK q11EdgeS005G024082P05LogDown q11EdgeS005G024082P05LogUp q11EdgeS005G024082P05LogY q11EdgeS005G024082P05LogH0 q11EdgeS005G024082P05LogP6 q11EdgeS005G024082P05LogPositive
    q11EdgeS005G024082P05LogDown_exact q11EdgeS005G024082P05LogUp_exact q11EdgeS005G024082P05LogY_exact q11EdgeS005G024082P05LogH0_exact q11EdgeS005G024082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P05LogDown = N3.frac (1182942685793) (1099511627776) := by simp only [q11EdgeS005G024082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P05LogUp = N3.frac (591471342897) (549755813888) := by simp only [q11EdgeS005G024082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P05LogY = N3.frac (83431058017) (2282454313569) := by simp only [q11EdgeS005G024082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G024082P05LogH0 = N3.frac (1478002607889390187494293214766529829263150269365475516388899422971607516514411499089667787580875796964933211092606540786900492) (1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385) := by simp only [q11EdgeS005G024082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P05LogP6 = N3.frac (113745182700610594775269432254998631399742568905239393604968679780332228897095141322557821007663354641422313919194637474831001797761) (19990567332515108600438937321412915020676731286534414855819152777426786821623143030266709388406057218632474745455265261257460814406685297405375890561) := by simp only [q11EdgeS005G024082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1182942685793 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G024082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2282454313569 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2282454313569 ≤ (83431058017 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G024082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3371970416785146684343837906801654572259734030303878882612037954559077007987758679447288645873905292785262714437282425932750187403571036065 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (83431058017 : Int) * (1478002607889390187494293214766529829263150269365475516388899422971607516514411499089667787580875796964933211092606540786900492 : Int) * (3371970416785146684343837906801654572259734030303878882612037954559077007987758679447288645873905292785262714437282425932750187403571036065 : Int) = (123311321328097014651586885057595791295014994483620165584635302092722009254067151397162015870916080696252455249197364264145571781657844364 : Int) * 2282454313569 * 1477344101364511251300315076585620705776867766253878626316048857616386912540156735313343143127620204131396700726214143161048385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogH0) = N3.frac (123311321328097014651586885057595791295014994483620165584635302092722009254067151397162015870916080696252455249197364264145571781657844364) (3371970416785146684343837906801654572259734030303878882612037954559077007987758679447288645873905292785262714437282425932750187403571036065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (3371970416785146684343837906801654572259734030303878882612037954559077007987758679447288645873905292785262714437282425932750187403571036065 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3371970416785146684343837906801654572259734030303878882612037954559077007987758679447288645873905292785262714437282425932750187403571036065 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (123311321328097014651586885057595791295014994483620165584635302092722009254067151397162015870916080696252455249197364264145571781657844364 : Int) * (3371970416785146684343837906801654572259734030303878882612037954559077007987758679447288645873905292785262714437282425932750187403571036065 : Int) = (246622642656194029303173770115191582590029988967240331169270604185444018508134302794324031741832161392504910498394728528291143563315688728 : Int) * 1 * 3371970416785146684343837906801654572259734030303878882612037954559077007987758679447288645873905292785262714437282425932750187403571036065 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogH0)) = N3.frac (246622642656194029303173770115191582590029988967240331169270604185444018508134302794324031741832161392504910498394728528291143563315688728) (3371970416785146684343837906801654572259734030303878882612037954559077007987758679447288645873905292785262714437282425932750187403571036065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (19990567332515108600438937321412915020676731286534414855819152777426786821623143030266709388406057218632474745455265261257460814406685297405375890561 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (45627556638790647574936342976045330478730038150457574112633780457804796553101146171551708768106755135995522502029825474280209172926526596493991845020829321322209 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (83431058017 : Int) * (113745182700610594775269432254998631399742568905239393604968679780332228897095141322557821007663354641422313919194637474831001797761 : Int) * (45627556638790647574936342976045330478730038150457574112633780457804796553101146171551708768106755135995522502029825474280209172926526596493991845020829321322209 : Int) = (9489880937048907274020381079273441954567520185197648023130040702220793004648468658451135675327462742693351303990714449077907688259229291699937 : Int) * 2282454313569 * 19990567332515108600438937321412915020676731286534414855819152777426786821623143030266709388406057218632474745455265261257460814406685297405375890561 := by decide +kernel
  have hBridge31 : (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogP6) = N3.frac (9489880937048907274020381079273441954567520185197648023130040702220793004648468658451135675327462742693351303990714449077907688259229291699937) (45627556638790647574936342976045330478730038150457574112633780457804796553101146171551708768106755135995522502029825474280209172926526596493991845020829321322209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2282454313569 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (83431058017 : Int) * (83431058017 : Int) * (5209597693529734977517761 : Int) = (6960741441836019972289 : Int) * 2282454313569 * 2282454313569 := by decide +kernel
  have hBridge36 : (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) = N3.frac (6960741441836019972289) (5209597693529734977517761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G024082P05LogY ^ 2) = (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogY) := pow_two q11EdgeS005G024082P05LogY
  have hBridge38 : (q11EdgeS005G024082P05LogY ^ 2) = N3.frac (6960741441836019972289) (5209597693529734977517761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5209597693529734977517761 - (6960741441836019972289 : Int) * 1) * (5209597693529734977517761 : Int) = (5202636952087898957545472 : Int) * 1 * 5209597693529734977517761 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G024082P05LogY ^ 2)) = N3.frac (5202636952087898957545472) (5209597693529734977517761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (45627556638790647574936342976045330478730038150457574112633780457804796553101146171551708768106755135995522502029825474280209172926526596493991845020829321322209 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5209597693529734977517761 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (45566591926528929530434067795467738509001498704482264781326332286310108837602655325675948975651518752308355480919388366374332422062845252055613548698502816595968 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5202636952087898957545472 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (9489880937048907274020381079273441954567520185197648023130040702220793004648468658451135675327462742693351303990714449077907688259229291699937 : Int) * 5209597693529734977517761 * (45566591926528929530434067795467738509001498704482264781326332286310108837602655325675948975651518752308355480919388366374332422062845252055613548698502816595968 : Int) = (9489880937048907274020381079273441954567520185197648023130040702220793004648468658451135675327462742693351303990714449077907688259229291699937 : Int) * 45627556638790647574936342976045330478730038150457574112633780457804796553101146171551708768106755135995522502029825474280209172926526596493991845020829321322209 * (5202636952087898957545472 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogP6) / ((1 : Rat) - (q11EdgeS005G024082P05LogY ^ 2))) = N3.frac (9489880937048907274020381079273441954567520185197648023130040702220793004648468658451135675327462742693351303990714449077907688259229291699937) (45566591926528929530434067795467738509001498704482264781326332286310108837602655325675948975651518752308355480919388366374332422062845252055613548698502816595968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (45566591926528929530434067795467738509001498704482264781326332286310108837602655325675948975651518752308355480919388366374332422062845252055613548698502816595968 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (22783295963264464765217033897733869254500749352241132390663166143155054418801327662837974487825759376154177740459694183187166211031422626027806774349251408297984 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (9489880937048907274020381079273441954567520185197648023130040702220793004648468658451135675327462742693351303990714449077907688259229291699937 : Int) * (22783295963264464765217033897733869254500749352241132390663166143155054418801327662837974487825759376154177740459694183187166211031422626027806774349251408297984 : Int) = (9489880937048907274020381079273441954567520185197648023130040702220793004648468658451135675327462742693351303990714449077907688259229291699937 : Int) * 1 * 45566591926528929530434067795467738509001498704482264781326332286310108837602655325675948975651518752308355480919388366374332422062845252055613548698502816595968 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogP6) / ((1 : Rat) - (q11EdgeS005G024082P05LogY ^ 2)))) = N3.frac (9489880937048907274020381079273441954567520185197648023130040702220793004648468658451135675327462742693351303990714449077907688259229291699937) (22783295963264464765217033897733869254500749352241132390663166143155054418801327662837974487825759376154177740459694183187166211031422626027806774349251408297984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G024082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G024082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G024082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G024082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((591471342897 : Int) * 1099511627776 - (1182942685793 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G024082P05LogUp - q11EdgeS005G024082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1182942685793 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1182942685793 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1182942685793 : Int) = (1 : Int) * 1099511627776 * (1182942685793 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G024082P05LogUp - q11EdgeS005G024082P05LogDown) / q11EdgeS005G024082P05LogDown) = N3.frac (1) (1182942685793) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3371970416785146684343837906801654572259734030303878882612037954559077007987758679447288645873905292785262714437282425932750187403571036065 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (22783295963264464765217033897733869254500749352241132390663166143155054418801327662837974487825759376154177740459694183187166211031422626027806774349251408297984 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (265805119571418755594198728806895141302508742442813211224403605003475634886015489399776369024633859388465406972029765470516939128699930636991079034074599763476480 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((246622642656194029303173770115191582590029988967240331169270604185444018508134302794324031741832161392504910498394728528291143563315688728 : Int) * 22783295963264464765217033897733869254500749352241132390663166143155054418801327662837974487825759376154177740459694183187166211031422626027806774349251408297984 - (9489880937048907274020381079273441954567520185197648023130040702220793004648468658451135675327462742693351303990714449077907688259229291699937 : Int) * 3371970416785146684343837906801654572259734030303878882612037954559077007987758679447288645873905292785262714437282425932750187403571036065) * (265805119571418755594198728806895141302508742442813211224403605003475634886015489399776369024633859388465406972029765470516939128699930636991079034074599763476480 : Int) = (19440728392495217491270352373501913695174248015843686923582800606673029210452800521234737435114672156958588055999884264222655487807702028772280246349852082558911 : Int) * 3371970416785146684343837906801654572259734030303878882612037954559077007987758679447288645873905292785262714437282425932750187403571036065 * 22783295963264464765217033897733869254500749352241132390663166143155054418801327662837974487825759376154177740459694183187166211031422626027806774349251408297984 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogP6) / ((1 : Rat) - (q11EdgeS005G024082P05LogY ^ 2))))) = N3.frac (19440728392495217491270352373501913695174248015843686923582800606673029210452800521234737435114672156958588055999884264222655487807702028772280246349852082558911) (265805119571418755594198728806895141302508742442813211224403605003475634886015489399776369024633859388465406972029765470516939128699930636991079034074599763476480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G024082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (265805119571418755594198728806895141302508742442813211224403605003475634886015489399776369024633859388465406972029765470516939128699930636991079034074599763476480 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (265805119571418755594198728806895141302508742442813211224403605003475634886015489399776369024633859388465406972029765470516939128699930636991079034074599763476480 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((19440728392495217491270352373501913695174248015843686923582800606673029210452800521234737435114672156958588055999884264222655487807702028772280246349852082558911 : Int) * 1 + (0 : Int) * 265805119571418755594198728806895141302508742442813211224403605003475634886015489399776369024633859388465406972029765470516939128699930636991079034074599763476480) * (265805119571418755594198728806895141302508742442813211224403605003475634886015489399776369024633859388465406972029765470516939128699930636991079034074599763476480 : Int) = (19440728392495217491270352373501913695174248015843686923582800606673029210452800521234737435114672156958588055999884264222655487807702028772280246349852082558911 : Int) * 265805119571418755594198728806895141302508742442813211224403605003475634886015489399776369024633859388465406972029765470516939128699930636991079034074599763476480 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogP6) / ((1 : Rat) - (q11EdgeS005G024082P05LogY ^ 2))))) + ((q11EdgeS005G024082P05LogK : Rat) * L2.lo)) = N3.frac (19440728392495217491270352373501913695174248015843686923582800606673029210452800521234737435114672156958588055999884264222655487807702028772280246349852082558911) (265805119571418755594198728806895141302508742442813211224403605003475634886015489399776369024633859388465406972029765470516939128699930636991079034074599763476480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3371970416785146684343837906801654572259734030303878882612037954559077007987758679447288645873905292785262714437282425932750187403571036065 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (22783295963264464765217033897733869254500749352241132390663166143155054418801327662837974487825759376154177740459694183187166211031422626027806774349251408297984 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((246622642656194029303173770115191582590029988967240331169270604185444018508134302794324031741832161392504910498394728528291143563315688728 : Int) * 22783295963264464765217033897733869254500749352241132390663166143155054418801327662837974487825759376154177740459694183187166211031422626027806774349251408297984 + (9489880937048907274020381079273441954567520185197648023130040702220793004648468658451135675327462742693351303990714449077907688259229291699937 : Int) * 3371970416785146684343837906801654572259734030303878882612037954559077007987758679447288645873905292785262714437282425932750187403571036065) * (797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440 : Int) = (58322185177485653138102722713929250266949419596671997590474814783854449250461250719159722630736822562455261440922044781202557742773117521770378917195606666672323 : Int) * 3371970416785146684343837906801654572259734030303878882612037954559077007987758679447288645873905292785262714437282425932750187403571036065 * 22783295963264464765217033897733869254500749352241132390663166143155054418801327662837974487825759376154177740459694183187166211031422626027806774349251408297984 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogP6) / ((1 : Rat) - (q11EdgeS005G024082P05LogY ^ 2))))) = N3.frac (58322185177485653138102722713929250266949419596671997590474814783854449250461250719159722630736822562455261440922044781202557742773117521770378917195606666672323) (797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1182942685793 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((58322185177485653138102722713929250266949419596671997590474814783854449250461250719159722630736822562455261440922044781202557742773117521770378917195606666672323 : Int) * 1182942685793 + (1 : Int) * 797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440) * (797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440 : Int) = (58322185178159747807515805220067763443564434105892974531987585471517633591208513315779496503449724477912450610833387704107055316591145942435918815540893021534403 : Int) * 797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440 * 1182942685793 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogP6) / ((1 : Rat) - (q11EdgeS005G024082P05LogY ^ 2))))) + ((q11EdgeS005G024082P05LogUp - q11EdgeS005G024082P05LogDown) / q11EdgeS005G024082P05LogDown)) = N3.frac (58322185178159747807515805220067763443564434105892974531987585471517633591208513315779496503449724477912450610833387704107055316591145942435918815540893021534403) (797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G024082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((58322185178159747807515805220067763443564434105892974531987585471517633591208513315779496503449724477912450610833387704107055316591145942435918815540893021534403 : Int) * 1 + (0 : Int) * 797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440) * (797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440 : Int) = (58322185178159747807515805220067763443564434105892974531987585471517633591208513315779496503449724477912450610833387704107055316591145942435918815540893021534403 : Int) * 797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogP6) / ((1 : Rat) - (q11EdgeS005G024082P05LogY ^ 2))))) + ((q11EdgeS005G024082P05LogUp - q11EdgeS005G024082P05LogDown) / q11EdgeS005G024082P05LogDown)) + ((q11EdgeS005G024082P05LogK : Rat) * L2.hi)) = N3.frac (58322185178159747807515805220067763443564434105892974531987585471517633591208513315779496503449724477912450610833387704107055316591145942435918815540893021534403) (797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (265805119571418755594198728806895141302508742442813211224403605003475634886015489399776369024633859388465406972029765470516939128699930636991079034074599763476480 : Nat) := by decide +kernel
  have hInt113 : (80417213010 : Int) * 265805119571418755594198728806895141302508742442813211224403605003475634886015489399776369024633859388465406972029765470516939128699930636991079034074599763476480 ≤ (19440728392495217491270352373501913695174248015843686923582800606673029210452800521234737435114672156958588055999884264222655487807702028772280246349852082558911 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (19440728392495217491270352373501913695174248015843686923582800606673029210452800521234737435114672156958588055999884264222655487807702028772280246349852082558911 : Int) * 1099511627776 < ((80417213010 : Int)+1) * 265805119571418755594198728806895141302508742442813211224403605003475634886015489399776369024633859388465406972029765470516939128699930636991079034074599763476480 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogP6) / ((1 : Rat) - (q11EdgeS005G024082P05LogY ^ 2))))) + ((q11EdgeS005G024082P05LogK : Rat) * L2.lo))) = N3.frac (80417213010) 1099511627776 := root129_rdn_cert (80417213010 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440 : Nat) := by decide +kernel
  have hInt117 : ((80417213012 : Int)-1) * 797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440 < (58322185178159747807515805220067763443564434105892974531987585471517633591208513315779496503449724477912450610833387704107055316591145942435918815540893021534403 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (58322185178159747807515805220067763443564434105892974531987585471517633591208513315779496503449724477912450610833387704107055316591145942435918815540893021534403 : Int) * 1099511627776 ≤ (80417213012 : Int) * 797415358714256266782596186420685423907526227328439633673210815010426904658046468199329107073901578165396220916089296411550817386099791910973237102223799290429440 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogP6) / ((1 : Rat) - (q11EdgeS005G024082P05LogY ^ 2))))) + ((q11EdgeS005G024082P05LogUp - q11EdgeS005G024082P05LogDown) / q11EdgeS005G024082P05LogDown)) + ((q11EdgeS005G024082P05LogK : Rat) * L2.hi))) = N3.frac (80417213012) 1099511627776 := root129_rup_cert (80417213012 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G024082P05LogPositive.lo = N3.frac (40208606505) (549755813888) := by simp only [q11EdgeS005G024082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G024082P05LogPositive.hi = N3.frac (20104303253) (274877906944) := by simp only [q11EdgeS005G024082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (80417213010 : Int) * 549755813888 = (40208606505 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogP6) / ((1 : Rat) - (q11EdgeS005G024082P05LogY ^ 2))))) + ((q11EdgeS005G024082P05LogK : Rat) * L2.lo))) = q11EdgeS005G024082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (80417213012 : Int) * 274877906944 = (20104303253 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P05LogY * q11EdgeS005G024082P05LogP6) / ((1 : Rat) - (q11EdgeS005G024082P05LogY ^ 2))))) + ((q11EdgeS005G024082P05LogUp - q11EdgeS005G024082P05LogDown) / q11EdgeS005G024082P05LogDown)) + ((q11EdgeS005G024082P05LogK : Rat) * L2.hi))) = q11EdgeS005G024082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G024082P05LogValue : QI := ⟨((40208606505 : Rat) / 549755813888), ((20104303253 : Rat) / 274877906944)⟩
theorem q11EdgeS005G024082P05LogValue_exact : logI q11EdgeS005G024082P05LogArgument = q11EdgeS005G024082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G024082P05LogArgument q11EdgeS005G024082P05LogK q11EdgeS005G024082P05LogPositive q11EdgeS005G024082P05LogValue q11EdgeS005G024082P05LogK_exact q11EdgeS005G024082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P05LogArgument = N3.frac (353723289238415793540992858703221116055810009) (328775750679687367684749675618066088506250000) := by simp only [q11EdgeS005G024082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (328775750679687367684749675618066088506250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 328775750679687367684749675618066088506250000 < (353723289238415793540992858703221116055810009 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G024082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P05LogPositive.lo = N3.frac (40208606505) (549755813888) := by simp only [q11EdgeS005G024082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G024082P05LogPositive.hi = N3.frac (20104303253) (274877906944) := by simp only [q11EdgeS005G024082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G024082P05LogValue.lo = N3.frac (40208606505) (549755813888) := by simp only [q11EdgeS005G024082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G024082P05LogValue.hi = N3.frac (20104303253) (274877906944) := by simp only [q11EdgeS005G024082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (40208606505 : Int) * 549755813888 = (40208606505 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082P05LogPositive.lo = q11EdgeS005G024082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (20104303253 : Int) * 274877906944 = (20104303253 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G024082P05LogPositive.hi = q11EdgeS005G024082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G024082P05AtanMagnitude : Rat := ((12197605257291305135003 : Rat) / 14315785525975000000000)
def q11EdgeS005G024082P05AtanReduced : Rat := ((12197605257291305135003 : Rat) / 14315785525975000000000)
def q11EdgeS005G024082P05AtanRatio : Rat := ((5843064451240220540012 : Rat) / 93855957875773915405009)
def q11EdgeS005G024082P05AtanDown : Rat := ((68450820293 : Rat) / 1099511627776)
def q11EdgeS005G024082P05AtanUp : Rat := ((34225410147 : Rat) / 549755813888)
def q11EdgeS005G024082P05AtanIndex : Nat := 3
theorem q11EdgeS005G024082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G024082P05AtanArgument = q11EdgeS005G024082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G024082P05AtanArgument = N3.frac (-12197605257291305135003) (14315785525975000000000) := by simp only [q11EdgeS005G024082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (14315785525975000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-12197605257291305135003 : Int) * 1 < (0 : Int) * 14315785525975000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G024082P05AtanArgument) = N3.frac (12197605257291305135003) (14315785525975000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-12197605257291305135003) (14315785525975000000000))
  have hBridge8 : q11EdgeS005G024082P05AtanMagnitude = N3.frac (12197605257291305135003) (14315785525975000000000) := by simp only [q11EdgeS005G024082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12197605257291305135003 : Int) * 14315785525975000000000 = (12197605257291305135003 : Int) * 14315785525975000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G024082P05AtanArgument) = q11EdgeS005G024082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G024082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082P05AtanMagnitude = q11EdgeS005G024082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G024082P05AtanMagnitude = N3.frac (12197605257291305135003) (14315785525975000000000) := by simp only [q11EdgeS005G024082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (14315785525975000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (12197605257291305135003 : Int) * 1 ≤ (1 : Int) * 14315785525975000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G024082P05AtanReduced = N3.frac (12197605257291305135003) (14315785525975000000000) := by simp only [q11EdgeS005G024082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12197605257291305135003 : Int) * 14315785525975000000000 = (12197605257291305135003 : Int) * 14315785525975000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082P05AtanMagnitude = q11EdgeS005G024082P05AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G024082P05AtanIndex_exact : atIdx q11EdgeS005G024082P05AtanReduced = q11EdgeS005G024082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G024082P05AtanReduced = N3.frac (12197605257291305135003) (14315785525975000000000) := by simp only [q11EdgeS005G024082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 14315785525975000000000 ≤ (12197605257291305135003 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (14315785525975000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 14315785525975000000000 ≤ (12197605257291305135003 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (14315785525975000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 14315785525975000000000 ≤ (12197605257291305135003 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G024082P05AtanIndex]
theorem q11EdgeS005G024082P05AtanRatio_exact : (q11EdgeS005G024082P05AtanReduced - (q11EdgeS005G024082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082P05AtanReduced * ((q11EdgeS005G024082P05AtanIndex : Rat) / 4)) = q11EdgeS005G024082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G024082P05AtanReduced = N3.frac (12197605257291305135003) (14315785525975000000000) := by simp only [q11EdgeS005G024082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G024082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G024082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G024082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G024082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((12197605257291305135003 : Int) * 4 - (3 : Int) * 14315785525975000000000) * (14315785525975000000000 : Int) = (1460766112810055135003 : Int) * 14315785525975000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082P05AtanReduced - ((q11EdgeS005G024082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1460766112810055135003) (14315785525975000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (57263142103900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12197605257291305135003 : Int) * (3 : Int) * (57263142103900000000000 : Int) = (36592815771873915405009 : Int) * 14315785525975000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P05AtanReduced * ((q11EdgeS005G024082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (36592815771873915405009) (57263142103900000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (57263142103900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57263142103900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 57263142103900000000000 + (36592815771873915405009 : Int) * 1) * (57263142103900000000000 : Int) = (93855957875773915405009 : Int) * 1 * 57263142103900000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G024082P05AtanReduced * ((q11EdgeS005G024082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (93855957875773915405009) (57263142103900000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (57263142103900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (93855957875773915405009 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (93855957875773915405009 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1460766112810055135003 : Int) * 57263142103900000000000 * (93855957875773915405009 : Int) = (5843064451240220540012 : Int) * 14315785525975000000000 * (93855957875773915405009 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G024082P05AtanReduced - ((q11EdgeS005G024082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P05AtanReduced * ((q11EdgeS005G024082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5843064451240220540012) (93855957875773915405009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G024082P05AtanRatio = N3.frac (5843064451240220540012) (93855957875773915405009) := by simp only [q11EdgeS005G024082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (93855957875773915405009 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (93855957875773915405009 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (5843064451240220540012 : Int) * 93855957875773915405009 = (5843064451240220540012 : Int) * 93855957875773915405009 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082P05AtanReduced - ((q11EdgeS005G024082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P05AtanReduced * ((q11EdgeS005G024082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082P05AtanDown_exact : rdn q11EdgeS005G024082P05AtanRatio = q11EdgeS005G024082P05AtanDown := by
  have hBridge1 : q11EdgeS005G024082P05AtanRatio = N3.frac (5843064451240220540012) (93855957875773915405009) := by simp only [q11EdgeS005G024082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (93855957875773915405009 : Nat) := by decide +kernel
  have hInt3 : (68450820293 : Int) * 93855957875773915405009 ≤ (5843064451240220540012 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5843064451240220540012 : Int) * 1099511627776 < ((68450820293 : Int)+1) * 93855957875773915405009 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G024082P05AtanRatio) = N3.frac (68450820293) 1099511627776 := root129_rdn_cert (68450820293 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P05AtanDown = N3.frac (68450820293) (1099511627776) := by simp only [q11EdgeS005G024082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (68450820293 : Int) * 1099511627776 = (68450820293 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G024082P05AtanRatio) = q11EdgeS005G024082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G024082P05AtanUp_exact : rup q11EdgeS005G024082P05AtanRatio = q11EdgeS005G024082P05AtanUp := by
  have hBridge1 : q11EdgeS005G024082P05AtanRatio = N3.frac (5843064451240220540012) (93855957875773915405009) := by simp only [q11EdgeS005G024082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (93855957875773915405009 : Nat) := by decide +kernel
  have hInt3 : ((68450820294 : Int)-1) * 93855957875773915405009 < (5843064451240220540012 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (5843064451240220540012 : Int) * 1099511627776 ≤ (68450820294 : Int) * 93855957875773915405009 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G024082P05AtanRatio) = N3.frac (68450820294) 1099511627776 := root129_rup_cert (68450820294 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P05AtanUp = N3.frac (34225410147) (549755813888) := by simp only [q11EdgeS005G024082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (68450820294 : Int) * 549755813888 = (34225410147 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G024082P05AtanRatio) = q11EdgeS005G024082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G024082P05AtanH0 : Rat := ((8935963164772556284626354351323778344126413844572074817976756226211468492750605730019917100180483370259823857466571153576733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G024082P05AtanH1 : Rat := ((2461343799740754958512522109458802518016192765867658395909226999192604986307676819294560150654420443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G024082P05AtanH2 : Rat := ((1221045497365683069097757657146072664581500898891670012033519415084377071213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G024082P05AtanH3 : Rat := ((144253883334822297046258593721907175320809145631439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G024082P05AtanH4 : Rat := ((13256014382571859696315295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G024082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P05AtanP1 : Rat := ((4685514798784580605849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G024082P05AtanP2 : Rat := ((21954048929629308882474156434078383893010801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G024082P05AtanP3 : Rat := ((102866021153018908433392655954439910015761376724066415445280775049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G024082P05AtanP4 : Rat := ((481980264404557803035979911533074877651880025819097056392861185885970796697856702661601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G024082P05AtanP5 : Rat := ((2258325661589660612625242372261862736215936663405994909898000519007388456304628690707143092245622363408304249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G024082P05AtanP6 : Rat := ((10581418307853333520027678435457387740404220017877110693303845176687182297346247401358458484878340598015348962576727298238140952401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G024082P05AtanH6_exact : hsum (-q11EdgeS005G024082P05AtanDown ^ 2) 6 0 = q11EdgeS005G024082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G024082P05AtanDown = N3.frac (68450820293) (1099511627776) := by simp only [q11EdgeS005G024082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68450820293 : Int) * (68450820293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4685514798784580605849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P05AtanDown ^ 2) = (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) := pow_two q11EdgeS005G024082P05AtanDown
  have hBridge8 : (q11EdgeS005G024082P05AtanDown ^ 2) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P05AtanDown ^ 2)) = N3.frac (-4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G024082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G024082P05AtanH5_exact : hsum (-q11EdgeS005G024082P05AtanDown ^ 2) 5 1 = q11EdgeS005G024082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G024082P05AtanDown = N3.frac (68450820293) (1099511627776) := by simp only [q11EdgeS005G024082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68450820293 : Int) * (68450820293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4685514798784580605849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P05AtanDown ^ 2) = (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) := pow_two q11EdgeS005G024082P05AtanDown
  have hBridge8 : (q11EdgeS005G024082P05AtanDown ^ 2) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P05AtanDown ^ 2)) = N3.frac (-4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4685514798784580605849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH6)) = q11EdgeS005G024082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P05AtanDown ^ 2) 5 0 q11EdgeS005G024082P05AtanH6 q11EdgeS005G024082P05AtanH5 q11EdgeS005G024082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_94942a151f10ec78 : q11EdgeS005G024082P05AtanH4 = N3.frac (13256014382571859696315295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P05AtanH4_exact : hsum (-q11EdgeS005G024082P05AtanDown ^ 2) 4 2 = q11EdgeS005G024082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G024082P05AtanDown = N3.frac (68450820293) (1099511627776) := by simp only [q11EdgeS005G024082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68450820293 : Int) * (68450820293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4685514798784580605849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P05AtanDown ^ 2) = (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) := pow_two q11EdgeS005G024082P05AtanDown
  have hBridge8 : (q11EdgeS005G024082P05AtanDown ^ 2) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P05AtanDown ^ 2)) = N3.frac (-4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P05AtanH4 = N3.frac (13256014382571859696315295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_94942a151f10ec78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4685514798784580605849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4685514798784580605849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH5) = N3.frac (-4685514798784580605849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4685514798784580605849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13256014382571859696315295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH5)) = N3.frac (13256014382571859696315295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13256014382571859696315295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13256014382571859696315295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH5)) = q11EdgeS005G024082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P05AtanDown ^ 2) 4 1 q11EdgeS005G024082P05AtanH5 q11EdgeS005G024082P05AtanH4 q11EdgeS005G024082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_124555a9d42137c1 : q11EdgeS005G024082P05AtanH3 = N3.frac (144253883334822297046258593721907175320809145631439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P05AtanH3_exact : hsum (-q11EdgeS005G024082P05AtanDown ^ 2) 3 3 = q11EdgeS005G024082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G024082P05AtanDown = N3.frac (68450820293) (1099511627776) := by simp only [q11EdgeS005G024082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68450820293 : Int) * (68450820293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4685514798784580605849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P05AtanDown ^ 2) = (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) := pow_two q11EdgeS005G024082P05AtanDown
  have hBridge8 : (q11EdgeS005G024082P05AtanDown ^ 2) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P05AtanDown ^ 2)) = N3.frac (-4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P05AtanH3 = N3.frac (144253883334822297046258593721907175320809145631439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_124555a9d42137c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P05AtanH4 = N3.frac (13256014382571859696315295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_94942a151f10ec78
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4685514798784580605849 : Int) * (13256014382571859696315295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-62111251562441693700886388143549089304025160455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH4) = N3.frac (-62111251562441693700886388143549089304025160455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-62111251562441693700886388143549089304025160455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144253883334822297046258593721907175320809145631439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH4)) = N3.frac (144253883334822297046258593721907175320809145631439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144253883334822297046258593721907175320809145631439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144253883334822297046258593721907175320809145631439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH4)) = q11EdgeS005G024082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P05AtanDown ^ 2) 3 2 q11EdgeS005G024082P05AtanH4 q11EdgeS005G024082P05AtanH3 q11EdgeS005G024082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0f814ff054290397 : q11EdgeS005G024082P05AtanH2 = N3.frac (1221045497365683069097757657146072664581500898891670012033519415084377071213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P05AtanH2_exact : hsum (-q11EdgeS005G024082P05AtanDown ^ 2) 2 4 = q11EdgeS005G024082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G024082P05AtanDown = N3.frac (68450820293) (1099511627776) := by simp only [q11EdgeS005G024082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68450820293 : Int) * (68450820293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4685514798784580605849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P05AtanDown ^ 2) = (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) := pow_two q11EdgeS005G024082P05AtanDown
  have hBridge8 : (q11EdgeS005G024082P05AtanDown ^ 2) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P05AtanDown ^ 2)) = N3.frac (-4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P05AtanH2 = N3.frac (1221045497365683069097757657146072664581500898891670012033519415084377071213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f814ff054290397
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P05AtanH3 = N3.frac (144253883334822297046258593721907175320809145631439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_124555a9d42137c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4685514798784580605849 : Int) * (144253883334822297046258593721907175320809145631439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-675903705147454260693502173753973377389088328626785188950736482281686711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH3) = N3.frac (-675903705147454260693502173753973377389088328626785188950736482281686711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-675903705147454260693502173753973377389088328626785188950736482281686711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221045497365683069097757657146072664581500898891670012033519415084377071213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH3)) = N3.frac (1221045497365683069097757657146072664581500898891670012033519415084377071213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221045497365683069097757657146072664581500898891670012033519415084377071213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221045497365683069097757657146072664581500898891670012033519415084377071213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH3)) = q11EdgeS005G024082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P05AtanDown ^ 2) 2 3 q11EdgeS005G024082P05AtanH3 q11EdgeS005G024082P05AtanH2 q11EdgeS005G024082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f14f47b7c6e9ce7a : q11EdgeS005G024082P05AtanH1 = N3.frac (2461343799740754958512522109458802518016192765867658395909226999192604986307676819294560150654420443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P05AtanH1_exact : hsum (-q11EdgeS005G024082P05AtanDown ^ 2) 1 5 = q11EdgeS005G024082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G024082P05AtanDown = N3.frac (68450820293) (1099511627776) := by simp only [q11EdgeS005G024082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68450820293 : Int) * (68450820293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4685514798784580605849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P05AtanDown ^ 2) = (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) := pow_two q11EdgeS005G024082P05AtanDown
  have hBridge8 : (q11EdgeS005G024082P05AtanDown ^ 2) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P05AtanDown ^ 2)) = N3.frac (-4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P05AtanH1 = N3.frac (2461343799740754958512522109458802518016192765867658395909226999192604986307676819294560150654420443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f14f47b7c6e9ce7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P05AtanH2 = N3.frac (1221045497365683069097757657146072664581500898891670012033519415084377071213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f814ff054290397
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4685514798784580605849 : Int) * (1221045497365683069097757657146072664581500898891670012033519415084377071213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5721226747896186653727961167030174349930957454275553379606057842058796968963015981961059757324837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH2) = N3.frac (-5721226747896186653727961167030174349930957454275553379606057842058796968963015981961059757324837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5721226747896186653727961167030174349930957454275553379606057842058796968963015981961059757324837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461343799740754958512522109458802518016192765867658395909226999192604986307676819294560150654420443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH2)) = N3.frac (2461343799740754958512522109458802518016192765867658395909226999192604986307676819294560150654420443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461343799740754958512522109458802518016192765867658395909226999192604986307676819294560150654420443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461343799740754958512522109458802518016192765867658395909226999192604986307676819294560150654420443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH2)) = q11EdgeS005G024082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P05AtanDown ^ 2) 1 4 q11EdgeS005G024082P05AtanH2 q11EdgeS005G024082P05AtanH1 q11EdgeS005G024082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6e07dc2fee6263f8 : q11EdgeS005G024082P05AtanH0 = N3.frac (8935963164772556284626354351323778344126413844572074817976756226211468492750605730019917100180483370259823857466571153576733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P05AtanH0_exact : hsum (-q11EdgeS005G024082P05AtanDown ^ 2) 0 6 = q11EdgeS005G024082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G024082P05AtanDown = N3.frac (68450820293) (1099511627776) := by simp only [q11EdgeS005G024082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68450820293 : Int) * (68450820293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4685514798784580605849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P05AtanDown ^ 2) = (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) := pow_two q11EdgeS005G024082P05AtanDown
  have hBridge8 : (q11EdgeS005G024082P05AtanDown ^ 2) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P05AtanDown ^ 2)) = N3.frac (-4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P05AtanH0 = N3.frac (8935963164772556284626354351323778344126413844572074817976756226211468492750605730019917100180483370259823857466571153576733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e07dc2fee6263f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P05AtanH1 = N3.frac (2461343799740754958512522109458802518016192765867658395909226999192604986307676819294560150654420443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f14f47b7c6e9ce7a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4685514798784580605849 : Int) * (2461343799740754958512522109458802518016192765867658395909226999192604986307676819294560150654420443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-11532662798581978531405579666657800426016727581184653981478444201875517537749009371804048935194215665580633418998910971107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH1) = N3.frac (-11532662798581978531405579666657800426016727581184653981478444201875517537749009371804048935194215665580633418998910971107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-11532662798581978531405579666657800426016727581184653981478444201875517537749009371804048935194215665580633418998910971107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8935963164772556284626354351323778344126413844572074817976756226211468492750605730019917100180483370259823857466571153576733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH1)) = N3.frac (8935963164772556284626354351323778344126413844572074817976756226211468492750605730019917100180483370259823857466571153576733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8935963164772556284626354351323778344126413844572074817976756226211468492750605730019917100180483370259823857466571153576733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8935963164772556284626354351323778344126413844572074817976756226211468492750605730019917100180483370259823857466571153576733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P05AtanDown ^ 2)) * q11EdgeS005G024082P05AtanH1)) = q11EdgeS005G024082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P05AtanDown ^ 2) 0 5 q11EdgeS005G024082P05AtanH1 q11EdgeS005G024082P05AtanH0 q11EdgeS005G024082P05AtanH1_exact hBridge33
theorem q11EdgeS005G024082P05AtanP0_exact : (q11EdgeS005G024082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G024082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d98f4ef6abef3ec6 : q11EdgeS005G024082P05AtanP1 = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P05AtanP1_exact : (q11EdgeS005G024082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G024082P05AtanP1 = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d98f4ef6abef3ec6
  have hBridge2 : q11EdgeS005G024082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P05AtanDown = N3.frac (68450820293) (1099511627776) := by simp only [q11EdgeS005G024082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68450820293 : Int) * (68450820293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4685514798784580605849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P05AtanDown ^ 2) = (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) := pow_two q11EdgeS005G024082P05AtanDown
  have hBridge10 : (q11EdgeS005G024082P05AtanDown ^ 2) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4685514798784580605849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4685514798784580605849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P05AtanP0 * (q11EdgeS005G024082P05AtanDown ^ 2)) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4685514798784580605849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4685514798784580605849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P05AtanP0 * (q11EdgeS005G024082P05AtanDown ^ 2)) = q11EdgeS005G024082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P05AtanDown ^ 2) 0 q11EdgeS005G024082P05AtanP0 q11EdgeS005G024082P05AtanP1 q11EdgeS005G024082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b772ae376ba7c4f3 : q11EdgeS005G024082P05AtanP2 = N3.frac (21954048929629308882474156434078383893010801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P05AtanP2_exact : (q11EdgeS005G024082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G024082P05AtanP2 = N3.frac (21954048929629308882474156434078383893010801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b772ae376ba7c4f3
  have hBridge2 : q11EdgeS005G024082P05AtanP1 = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d98f4ef6abef3ec6
  have hBridge3 : q11EdgeS005G024082P05AtanDown = N3.frac (68450820293) (1099511627776) := by simp only [q11EdgeS005G024082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68450820293 : Int) * (68450820293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4685514798784580605849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P05AtanDown ^ 2) = (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) := pow_two q11EdgeS005G024082P05AtanDown
  have hBridge10 : (q11EdgeS005G024082P05AtanDown ^ 2) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4685514798784580605849 : Int) * (4685514798784580605849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (21954048929629308882474156434078383893010801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P05AtanP1 * (q11EdgeS005G024082P05AtanDown ^ 2)) = N3.frac (21954048929629308882474156434078383893010801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21954048929629308882474156434078383893010801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (21954048929629308882474156434078383893010801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P05AtanP1 * (q11EdgeS005G024082P05AtanDown ^ 2)) = q11EdgeS005G024082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P05AtanDown ^ 2) 1 q11EdgeS005G024082P05AtanP1 q11EdgeS005G024082P05AtanP2 q11EdgeS005G024082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d8972d1d6fcbce49 : q11EdgeS005G024082P05AtanP3 = N3.frac (102866021153018908433392655954439910015761376724066415445280775049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P05AtanP3_exact : (q11EdgeS005G024082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G024082P05AtanP3 = N3.frac (102866021153018908433392655954439910015761376724066415445280775049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d8972d1d6fcbce49
  have hBridge2 : q11EdgeS005G024082P05AtanP2 = N3.frac (21954048929629308882474156434078383893010801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b772ae376ba7c4f3
  have hBridge3 : q11EdgeS005G024082P05AtanDown = N3.frac (68450820293) (1099511627776) := by simp only [q11EdgeS005G024082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68450820293 : Int) * (68450820293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4685514798784580605849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P05AtanDown ^ 2) = (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) := pow_two q11EdgeS005G024082P05AtanDown
  have hBridge10 : (q11EdgeS005G024082P05AtanDown ^ 2) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21954048929629308882474156434078383893010801 : Int) * (4685514798784580605849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (102866021153018908433392655954439910015761376724066415445280775049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P05AtanP2 * (q11EdgeS005G024082P05AtanDown ^ 2)) = N3.frac (102866021153018908433392655954439910015761376724066415445280775049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102866021153018908433392655954439910015761376724066415445280775049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (102866021153018908433392655954439910015761376724066415445280775049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P05AtanP2 * (q11EdgeS005G024082P05AtanDown ^ 2)) = q11EdgeS005G024082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P05AtanDown ^ 2) 2 q11EdgeS005G024082P05AtanP2 q11EdgeS005G024082P05AtanP3 q11EdgeS005G024082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4d3e275a86fe9fd8 : q11EdgeS005G024082P05AtanP4 = N3.frac (481980264404557803035979911533074877651880025819097056392861185885970796697856702661601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P05AtanP4_exact : (q11EdgeS005G024082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G024082P05AtanP4 = N3.frac (481980264404557803035979911533074877651880025819097056392861185885970796697856702661601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d3e275a86fe9fd8
  have hBridge2 : q11EdgeS005G024082P05AtanP3 = N3.frac (102866021153018908433392655954439910015761376724066415445280775049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d8972d1d6fcbce49
  have hBridge3 : q11EdgeS005G024082P05AtanDown = N3.frac (68450820293) (1099511627776) := by simp only [q11EdgeS005G024082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68450820293 : Int) * (68450820293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4685514798784580605849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P05AtanDown ^ 2) = (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) := pow_two q11EdgeS005G024082P05AtanDown
  have hBridge10 : (q11EdgeS005G024082P05AtanDown ^ 2) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102866021153018908433392655954439910015761376724066415445280775049 : Int) * (4685514798784580605849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (481980264404557803035979911533074877651880025819097056392861185885970796697856702661601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P05AtanP3 * (q11EdgeS005G024082P05AtanDown ^ 2)) = N3.frac (481980264404557803035979911533074877651880025819097056392861185885970796697856702661601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (481980264404557803035979911533074877651880025819097056392861185885970796697856702661601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (481980264404557803035979911533074877651880025819097056392861185885970796697856702661601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P05AtanP3 * (q11EdgeS005G024082P05AtanDown ^ 2)) = q11EdgeS005G024082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P05AtanDown ^ 2) 3 q11EdgeS005G024082P05AtanP3 q11EdgeS005G024082P05AtanP4 q11EdgeS005G024082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ac41ad63c1a0cb5d : q11EdgeS005G024082P05AtanP5 = N3.frac (2258325661589660612625242372261862736215936663405994909898000519007388456304628690707143092245622363408304249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P05AtanP5_exact : (q11EdgeS005G024082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G024082P05AtanP5 = N3.frac (2258325661589660612625242372261862736215936663405994909898000519007388456304628690707143092245622363408304249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac41ad63c1a0cb5d
  have hBridge2 : q11EdgeS005G024082P05AtanP4 = N3.frac (481980264404557803035979911533074877651880025819097056392861185885970796697856702661601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d3e275a86fe9fd8
  have hBridge3 : q11EdgeS005G024082P05AtanDown = N3.frac (68450820293) (1099511627776) := by simp only [q11EdgeS005G024082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68450820293 : Int) * (68450820293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4685514798784580605849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P05AtanDown ^ 2) = (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) := pow_two q11EdgeS005G024082P05AtanDown
  have hBridge10 : (q11EdgeS005G024082P05AtanDown ^ 2) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (481980264404557803035979911533074877651880025819097056392861185885970796697856702661601 : Int) * (4685514798784580605849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2258325661589660612625242372261862736215936663405994909898000519007388456304628690707143092245622363408304249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P05AtanP4 * (q11EdgeS005G024082P05AtanDown ^ 2)) = N3.frac (2258325661589660612625242372261862736215936663405994909898000519007388456304628690707143092245622363408304249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2258325661589660612625242372261862736215936663405994909898000519007388456304628690707143092245622363408304249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2258325661589660612625242372261862736215936663405994909898000519007388456304628690707143092245622363408304249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P05AtanP4 * (q11EdgeS005G024082P05AtanDown ^ 2)) = q11EdgeS005G024082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P05AtanDown ^ 2) 4 q11EdgeS005G024082P05AtanP4 q11EdgeS005G024082P05AtanP5 q11EdgeS005G024082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b84aa9064200cece : q11EdgeS005G024082P05AtanP6 = N3.frac (10581418307853333520027678435457387740404220017877110693303845176687182297346247401358458484878340598015348962576727298238140952401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P05AtanP6_exact : (q11EdgeS005G024082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G024082P05AtanP6 = N3.frac (10581418307853333520027678435457387740404220017877110693303845176687182297346247401358458484878340598015348962576727298238140952401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b84aa9064200cece
  have hBridge2 : q11EdgeS005G024082P05AtanP5 = N3.frac (2258325661589660612625242372261862736215936663405994909898000519007388456304628690707143092245622363408304249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ac41ad63c1a0cb5d
  have hBridge3 : q11EdgeS005G024082P05AtanDown = N3.frac (68450820293) (1099511627776) := by simp only [q11EdgeS005G024082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68450820293 : Int) * (68450820293 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4685514798784580605849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P05AtanDown ^ 2) = (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanDown) := pow_two q11EdgeS005G024082P05AtanDown
  have hBridge10 : (q11EdgeS005G024082P05AtanDown ^ 2) = N3.frac (4685514798784580605849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2258325661589660612625242372261862736215936663405994909898000519007388456304628690707143092245622363408304249 : Int) * (4685514798784580605849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10581418307853333520027678435457387740404220017877110693303845176687182297346247401358458484878340598015348962576727298238140952401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P05AtanP5 * (q11EdgeS005G024082P05AtanDown ^ 2)) = N3.frac (10581418307853333520027678435457387740404220017877110693303845176687182297346247401358458484878340598015348962576727298238140952401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10581418307853333520027678435457387740404220017877110693303845176687182297346247401358458484878340598015348962576727298238140952401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10581418307853333520027678435457387740404220017877110693303845176687182297346247401358458484878340598015348962576727298238140952401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P05AtanP5 * (q11EdgeS005G024082P05AtanDown ^ 2)) = q11EdgeS005G024082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P05AtanDown ^ 2) 5 q11EdgeS005G024082P05AtanP5 q11EdgeS005G024082P05AtanP6 q11EdgeS005G024082P05AtanP5_exact hBridge19
def q11EdgeS005G024082P05AtanSeries : QI := ⟨((9613090530536965969794821181614640516770822307052168838878671506886120891808581068512526914476267411712068747868170522885940788247581165720170164862895150084227 : Rat) / (45045 * 2 ^ 520)), ((9613090530677590152689672890663000390212444975685993462195070516574276995147208261180062446234167261485738503393932109566298300229056254045808534523211854368637 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G024082P05AtanShifted : QI := ⟨((10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G024082P05AtanPositive : QI := ⟨((10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G024082P05AtanValue : QI := ⟨((-193974885959 : Rat) / 274877906944), ((-387949771917 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_11759fa2d3c42bdd : q11EdgeS005G024082P05AtanSeries.lo = N3.frac (9613090530536965969794821181614640516770822307052168838878671506886120891808581068512526914476267411712068747868170522885940788247581165720170164862895150084227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6671c5d9efd66edc : q11EdgeS005G024082P05AtanSeries.hi = N3.frac (9613090530677590152689672890663000390212444975685993462195070516574276995147208261180062446234167261485738503393932109566298300229056254045808534523211854368637) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P05AtanSeries_exact : atser q11EdgeS005G024082P05AtanRatio = q11EdgeS005G024082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G024082P05AtanRatio q11EdgeS005G024082P05AtanDown q11EdgeS005G024082P05AtanUp q11EdgeS005G024082P05AtanH0 q11EdgeS005G024082P05AtanP6 q11EdgeS005G024082P05AtanSeries
    q11EdgeS005G024082P05AtanDown_exact q11EdgeS005G024082P05AtanUp_exact q11EdgeS005G024082P05AtanH0_exact q11EdgeS005G024082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P05AtanDown = N3.frac (68450820293) (1099511627776) := by simp only [q11EdgeS005G024082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P05AtanUp = N3.frac (34225410147) (549755813888) := by simp only [q11EdgeS005G024082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P05AtanH0 = N3.frac (8935963164772556284626354351323778344126413844572074817976756226211468492750605730019917100180483370259823857466571153576733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6e07dc2fee6263f8
  have hBridge7 : q11EdgeS005G024082P05AtanP6 = N3.frac (10581418307853333520027678435457387740404220017877110693303845176687182297346247401358458484878340598015348962576727298238140952401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b84aa9064200cece
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (68450820293 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G024082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (68450820293 : Int) * (8935963164772556284626354351323778344126413844572074817976756226211468492750605730019917100180483370259823857466571153576733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (611674008736713798457186340354202538091562266149350326851477626291470086012903286092489420735211945043530183585278308288378654769042769 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanH0) = N3.frac (611674008736713798457186340354202538091562266149350326851477626291470086012903286092489420735211945043530183585278308288378654769042769) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (68450820293 : Int) * (10581418307853333520027678435457387740404220017877110693303845176687182297346247401358458484878340598015348962576727298238140952401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (724306763035928683380407732971485047477630599622539351425410144635309148512178871668306085823908350242794804293023542515766401851204717873493 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanP6) = N3.frac (724306763035928683380407732971485047477630599622539351425410144635309148512178871668306085823908350242794804293023542515766401851204717873493) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (724306763035928683380407732971485047477630599622539351425410144635309148512178871668306085823908350242794804293023542515766401851204717873493 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (724306763035928683380407732971485047477630599622539351425410144635309148512178871668306085823908350242794804293023542515766401851204717873493 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanP6) / (13 : Rat)) = N3.frac (724306763035928683380407732971485047477630599622539351425410144635309148512178871668306085823908350242794804293023542515766401851204717873493) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((611674008736713798457186340354202538091562266149350326851477626291470086012903286092489420735211945043530183585278308288378654769042769 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (724306763035928683380407732971485047477630599622539351425410144635309148512178871668306085823908350242794804293023542515766401851204717873493 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9613090530536965969794821181614640516770822307052168838878671506886120891808581068512526914476267411712068747868170522885940788247581165720170164862895150084227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanH0) - ((q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanP6) / (13 : Rat))) = N3.frac (9613090530536965969794821181614640516770822307052168838878671506886120891808581068512526914476267411712068747868170522885940788247581165720170164862895150084227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((611674008736713798457186340354202538091562266149350326851477626291470086012903286092489420735211945043530183585278308288378654769042769 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (724306763035928683380407732971485047477630599622539351425410144635309148512178871668306085823908350242794804293023542515766401851204717873493 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9613090530536970989240689020600416342996411799443547858858726891083826269900883391204926103875848073073243507553037705453934538900730799981334993711590013390717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanH0) + ((q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanP6) / (13 : Rat))) = N3.frac (9613090530536970989240689020600416342996411799443547858858726891083826269900883391204926103875848073073243507553037705453934538900730799981334993711590013390717) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((34225410147 : Int) * 1099511627776 - (68450820293 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G024082P05AtanUp - q11EdgeS005G024082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9613090530536970989240689020600416342996411799443547858858726891083826269900883391204926103875848073073243507553037705453934538900730799981334993711590013390717 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9613090530677590152689672890663000390212444975685993462195070516574276995147208261180062446234167261485738503393932109566298300229056254045808534523211854368637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanH0) + ((q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P05AtanUp - q11EdgeS005G024082P05AtanDown)) = N3.frac (9613090530677590152689672890663000390212444975685993462195070516574276995147208261180062446234167261485738503393932109566298300229056254045808534523211854368637) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G024082P05AtanSeries.lo = N3.frac (9613090530536965969794821181614640516770822307052168838878671506886120891808581068512526914476267411712068747868170522885940788247581165720170164862895150084227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11759fa2d3c42bdd
  have hBridge52 : q11EdgeS005G024082P05AtanSeries.hi = N3.frac (9613090530677590152689672890663000390212444975685993462195070516574276995147208261180062446234167261485738503393932109566298300229056254045808534523211854368637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6671c5d9efd66edc
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9613090530536965969794821181614640516770822307052168838878671506886120891808581068512526914476267411712068747868170522885940788247581165720170164862895150084227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9613090530536965969794821181614640516770822307052168838878671506886120891808581068512526914476267411712068747868170522885940788247581165720170164862895150084227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanH0) - ((q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanP6) / (13 : Rat))) = q11EdgeS005G024082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9613090530677590152689672890663000390212444975685993462195070516574276995147208261180062446234167261485738503393932109566298300229056254045808534523211854368637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9613090530677590152689672890663000390212444975685993462195070516574276995147208261180062446234167261485738503393932109566298300229056254045808534523211854368637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanH0) + ((q11EdgeS005G024082P05AtanDown * q11EdgeS005G024082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P05AtanUp - q11EdgeS005G024082P05AtanDown)) = q11EdgeS005G024082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_579fd7d1319df586 : q11EdgeS005G024082P05AtanShifted.lo = N3.frac (10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b12b76c28603d6a : q11EdgeS005G024082P05AtanShifted.hi = N3.frac (10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P05AtanShifted_exact : atanS q11EdgeS005G024082P05AtanReduced = q11EdgeS005G024082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G024082P05AtanReduced q11EdgeS005G024082P05AtanRatio q11EdgeS005G024082P05AtanIndex q11EdgeS005G024082P05AtanSeries q11EdgeS005G024082P05AtanShifted
    q11EdgeS005G024082P05AtanIndex_exact q11EdgeS005G024082P05AtanRatio_exact q11EdgeS005G024082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P05AtanSeries.lo = N3.frac (9613090530536965969794821181614640516770822307052168838878671506886120891808581068512526914476267411712068747868170522885940788247581165720170164862895150084227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11759fa2d3c42bdd
  have hBridge9 : q11EdgeS005G024082P05AtanSeries.hi = N3.frac (9613090530677590152689672890663000390212444975685993462195070516574276995147208261180062446234167261485738503393932109566298300229056254045808534523211854368637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6671c5d9efd66edc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9613090530536965969794821181614640516770822307052168838878671506886120891808581068512526914476267411712068747868170522885940788247581165720170164862895150084227 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G024082P05AtanSeries.lo) = N3.frac (10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9613090530677590152689672890663000390212444975685993462195070516574276995147208261180062446234167261485738503393932109566298300229056254045808534523211854368637 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G024082P05AtanSeries.hi) = N3.frac (10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G024082P05AtanShifted.lo = N3.frac (10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_579fd7d1319df586
  have hBridge21 : q11EdgeS005G024082P05AtanShifted.hi = N3.frac (10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b12b76c28603d6a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G024082P05AtanSeries.lo) = q11EdgeS005G024082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G024082P05AtanSeries.hi) = q11EdgeS005G024082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G024082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_745d53941062adc0 : q11EdgeS005G024082P05AtanPositive.lo = N3.frac (10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed7224d2a8e5e98b : q11EdgeS005G024082P05AtanPositive.hi = N3.frac (10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P05AtanPositive_exact : atanP q11EdgeS005G024082P05AtanMagnitude = q11EdgeS005G024082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082P05AtanMagnitude q11EdgeS005G024082P05AtanReduced q11EdgeS005G024082P05AtanShifted q11EdgeS005G024082P05AtanPositive
    q11EdgeS005G024082P05AtanReduced_exact q11EdgeS005G024082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P05AtanMagnitude = N3.frac (12197605257291305135003) (14315785525975000000000) := by simp only [q11EdgeS005G024082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (14315785525975000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (12197605257291305135003 : Int) * 1 ≤ (1 : Int) * 14315785525975000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082P05AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P05AtanShifted.lo = N3.frac (10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_579fd7d1319df586
  have hBridge10 : q11EdgeS005G024082P05AtanShifted.hi = N3.frac (10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b12b76c28603d6a
  have hBridge11 : q11EdgeS005G024082P05AtanPositive.lo = N3.frac (10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_745d53941062adc0
  have hBridge12 : q11EdgeS005G024082P05AtanPositive.hi = N3.frac (10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed7224d2a8e5e98b
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G024082P05AtanShifted.lo = q11EdgeS005G024082P05AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G024082P05AtanShifted.hi = q11EdgeS005G024082P05AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G024082P05AtanValue_exact : atanI q11EdgeS005G024082P05AtanArgument = q11EdgeS005G024082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G024082P05AtanArgument q11EdgeS005G024082P05AtanMagnitude q11EdgeS005G024082P05AtanPositive q11EdgeS005G024082P05AtanValue
    q11EdgeS005G024082P05AtanMagnitude_exact q11EdgeS005G024082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P05AtanArgument = N3.frac (-12197605257291305135003) (14315785525975000000000) := by simp only [q11EdgeS005G024082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (14315785525975000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-12197605257291305135003 : Int) * 1 < (0 : Int) * 14315785525975000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P05AtanPositive.lo = N3.frac (10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_745d53941062adc0
  have hBridge10 : q11EdgeS005G024082P05AtanPositive.hi = N3.frac (10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed7224d2a8e5e98b
  have hBridge11 : (-q11EdgeS005G024082P05AtanPositive.hi) = N3.frac (-10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-775899543836 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5720795402849651386727378763916976827235687616046018410541367459732425141572364402507074672316335554153469137969264354074314496302148172990401638785990400142454905480281063424 rfl
  have hInt14 : (-10405191876851267956049893609775161136530460520736635926651599019946735757957346593048202275652153941532581171009012401844439438617767551029814754732070919186973706120495576301 : Int) * 1099511627776 < ((-775899543836 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9024192590418519666747034225442943553924176480354966933686118507856609544332492129964615458565699721732699930683329985786704635808792580018316713740353791857545094519718936575 rfl
  have hBridge15 : (rdn (-q11EdgeS005G024082P05AtanPositive.hi)) = N3.frac (-775899543836) 1099511627776 := root129_rdn_cert (-775899543836 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G024082P05AtanPositive.lo) = N3.frac (-10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-775899543834 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5721321746108968649978128525045406150911156568129514400103465692625707954986899550600317518543549051729379313636380856120973483471658638032887395791907309448220609948644540415 rfl
  have hInt19 : (-10405191876837856988885905103996977053474267881444764350146667582813363098329268704947860294898639312339504073589983242594672739002785926812707034391815151136333724035059075859 : Int) * 1099511627776 ≤ (-775899543834 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9023666247159202403496284464314514230248707528271470944124020274963326730917956981871372612338486224156789755016213483740045648639282114975830956734436882551779390051355459584 rfl
  have hBridge20 : (rup (-q11EdgeS005G024082P05AtanPositive.lo)) = N3.frac (-775899543834) 1099511627776 := root129_rup_cert (-775899543834 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G024082P05AtanValue.lo = N3.frac (-193974885959) (274877906944) := by simp only [q11EdgeS005G024082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G024082P05AtanValue.hi = N3.frac (-387949771917) (549755813888) := by simp only [q11EdgeS005G024082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-775899543836 : Int) * 274877906944 = (-193974885959 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G024082P05AtanPositive.hi)) = q11EdgeS005G024082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-775899543834 : Int) * 549755813888 = (-387949771917 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G024082P05AtanPositive.lo)) = q11EdgeS005G024082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G024082P05 : EV := ⟨⟨((100007235533 : Rat) / 1099511627776), ((100007235537 : Rat) / 1099511627776)⟩, ⟨((40208606505 : Rat) / 1099511627776), ((20104303253 : Rat) / 549755813888)⟩, ⟨((-193974885959 : Rat) / 274877906944), ((-387949771917 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G024082P05AtU_exact : edge q11EdgeS005G024082P05U q11EdgeS005G024082Y = q11EdgeS005G024082P05 := by
  refine q11Edge082_exact q11EdgeS005G024082P05U q11EdgeS005G024082Y q11EdgeS005G024082P05LogArgument q11EdgeS005G024082P05AtanArgument q11EdgeS005G024082P05LogValue q11EdgeS005G024082P05AtanValue q11EdgeS005G024082P05
    q11EdgeS005G024082P05LogArgument_exact q11EdgeS005G024082P05AtanArgument_exact q11EdgeS005G024082P05LogValue_exact q11EdgeS005G024082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P05U = N3.frac (-12197605257291305135003) (18132174460877199702500) := by simp only [q11EdgeS005G024082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-12197605257291305135003 : Int) * 1 < (0 : Int) * 18132174460877199702500 := by decide +kernel
  have hBridge19 : q11EdgeS005G024082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 7252869784350879881 ≤ (5726314210390000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G024082P05LogValue.lo = N3.frac (40208606505) (549755813888) := by simp only [q11EdgeS005G024082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G024082P05LogValue.hi = N3.frac (20104303253) (274877906944) := by simp only [q11EdgeS005G024082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (40208606505 : Int) * (1099511627776 : Int) = (40208606505 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P05LogValue.lo) = N3.frac (40208606505) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (20104303253 : Int) * (549755813888 : Int) = (20104303253 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P05LogValue.hi) = N3.frac (20104303253) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G024082P05AtanValue.lo = N3.frac (-193974885959) (274877906944) := by simp only [q11EdgeS005G024082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G024082P05AtanValue.hi = N3.frac (-387949771917) (549755813888) := by simp only [q11EdgeS005G024082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((20104303253 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-529651510635 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P05LogValue.hi) - (1 : Rat)) = N3.frac (-529651510635) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (18132174460877199702500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1993653665659750507374039793664000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-12197605257291305135003 : Int) * (-529651510635 : Int) * (1993653665659750507374039793664000 : Int) = (1292096010130751522601014313051381 : Int) * 18132174460877199702500 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P05LogValue.hi) - (1 : Rat))) = N3.frac (1292096010130751522601014313051381) (1993653665659750507374039793664000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (15575419262966800838859685888 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5726314210390000000 : Int) * (-193974885959 : Int) * (15575419262966800838859685888 : Int) = (-8677821452545323304015703125 : Int) * 7252869784350879881 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G024082Y * q11EdgeS005G024082P05AtanValue.lo) = N3.frac (-8677821452545323304015703125) (15575419262966800838859685888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1993653665659750507374039793664000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (15575419262966800838859685888 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1993653665659750507374039793664000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1292096010130751522601014313051381 : Int) * 15575419262966800838859685888 + (-8677821452545323304015703125 : Int) * 1993653665659750507374039793664000) * (1993653665659750507374039793664000 : Int) = (181334864204950139687004313051381 : Int) * 1993653665659750507374039793664000 * 15575419262966800838859685888 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P05AtanValue.lo)) = N3.frac (181334864204950139687004313051381) (1993653665659750507374039793664000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((40208606505 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1059303021271 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1059303021271) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (18132174460877199702500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-12197605257291305135003 : Int) * (-1059303021271 : Int) * (19936536656597505073740397936640000 : Int) = (12920960101319712831267434435648813 : Int) * 18132174460877199702500 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P05LogValue.lo) - (1 : Rat))) = N3.frac (12920960101319712831267434435648813) (19936536656597505073740397936640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5726314210390000000 : Int) * (-387949771917 : Int) * (31150838525933601677719371776 : Int) = (-17355642905045909778262734375 : Int) * 7252869784350879881 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G024082Y * q11EdgeS005G024082P05AtanValue.hi) = N3.frac (-17355642905045909778262734375) (31150838525933601677719371776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((12920960101319712831267434435648813 : Int) * 31150838525933601677719371776 + (-17355642905045909778262734375 : Int) * 19936536656597505073740397936640000) * (19936536656597505073740397936640000 : Int) = (1813348642090330573179284435648813 : Int) * 19936536656597505073740397936640000 * 31150838525933601677719371776 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P05AtanValue.hi)) = N3.frac (1813348642090330573179284435648813) (19936536656597505073740397936640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1993653665659750507374039793664000 : Nat) := by decide +kernel
  have hInt79 : (100007235533 : Int) * 1993653665659750507374039793664000 ≤ (181334864204950139687004313051381 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (181334864204950139687004313051381 : Int) * 1099511627776 < ((100007235533 : Int)+1) * 1993653665659750507374039793664000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P05AtanValue.lo))) = N3.frac (100007235533) 1099511627776 := root129_rdn_cert (100007235533 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (19936536656597505073740397936640000 : Nat) := by decide +kernel
  have hInt83 : ((100007235537 : Int)-1) * 19936536656597505073740397936640000 < (1813348642090330573179284435648813 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1813348642090330573179284435648813 : Int) * 1099511627776 ≤ (100007235537 : Int) * 19936536656597505073740397936640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P05AtanValue.hi))) = N3.frac (100007235537) 1099511627776 := root129_rup_cert (100007235537 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G024082P05.g.lo = N3.frac (100007235533) (1099511627776) := by simp only [q11EdgeS005G024082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (100007235533 : Int) * 1099511627776 = (100007235533 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P05AtanValue.lo))) = q11EdgeS005G024082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G024082P05.g.hi = N3.frac (100007235537) (1099511627776) := by simp only [q11EdgeS005G024082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (100007235537 : Int) * 1099511627776 = (100007235537 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G024082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P05AtanValue.hi))) = q11EdgeS005G024082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G024082P05.l.lo = N3.frac (40208606505) (1099511627776) := by simp only [q11EdgeS005G024082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (40208606505 : Int) * 1099511627776 = (40208606505 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P05LogValue.lo) = q11EdgeS005G024082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G024082P05.l.hi = N3.frac (20104303253) (549755813888) := by simp only [q11EdgeS005G024082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (20104303253 : Int) * 549755813888 = (20104303253 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P05LogValue.hi) = q11EdgeS005G024082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G024082P05.a.lo = N3.frac (-193974885959) (274877906944) := by simp only [q11EdgeS005G024082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-193974885959 : Int) * 274877906944 = (-193974885959 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G024082P05AtanValue.lo = q11EdgeS005G024082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G024082P05.a.hi = N3.frac (-387949771917) (549755813888) := by simp only [q11EdgeS005G024082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-387949771917 : Int) * 549755813888 = (-387949771917 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G024082P05AtanValue.hi = q11EdgeS005G024082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G024082P05_exact : edge (q11EdgeS005G024082X - pinnedEdge 5) q11EdgeS005G024082Y = q11EdgeS005G024082P05 := by
  rw [q11EdgeS005G024082P05U_exact]
  exact q11EdgeS005G024082P05AtU_exact

end Li2Lean.P0.Q11Data
end
