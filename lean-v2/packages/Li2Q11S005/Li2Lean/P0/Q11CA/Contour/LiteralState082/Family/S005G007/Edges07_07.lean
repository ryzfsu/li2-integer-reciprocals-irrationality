/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G007.Coordinates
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

def q11EdgeS005G007082P07U : Rat := ((16822677006531227 : Rat) / 488023308495505625)
def q11EdgeS005G007082P07LogArgument : Rat := ((312337510481986336460137014926125529 : Rat) / 238166749634899452735740824406640625)
def q11EdgeS005G007082P07AtanArgument : Rat := ((16822677006531227 : Rat) / 558618392125000000)
theorem q11EdgeS005G007082P07U_exact : q11EdgeS005G007082X - pinnedEdge 7 = q11EdgeS005G007082P07U := by
  have hBridge1 : q11EdgeS005G007082X = N3.frac (4526791192511800441) (3904186467964045000) := by simp only [q11EdgeS005G007082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (488023308495505625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((4526791192511800441 : Int) * 32 - (36 : Int) * 3904186467964045000) * (488023308495505625 : Int) = (16822677006531227 : Int) * 3904186467964045000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082X - pinnedEdge 7) = N3.frac (16822677006531227) (488023308495505625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G007082P07U = N3.frac (16822677006531227) (488023308495505625) := by simp only [q11EdgeS005G007082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (488023308495505625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (488023308495505625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (16822677006531227 : Int) * 488023308495505625 = (16822677006531227 : Int) * 488023308495505625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G007082X - pinnedEdge 7) = q11EdgeS005G007082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G007082P07LogArgument_exact : q11EdgeS005G007082P07U ^ 2 + q11EdgeS005G007082Y ^ 2 = q11EdgeS005G007082P07LogArgument := by
  have hBridge1 : q11EdgeS005G007082P07U = N3.frac (16822677006531227) (488023308495505625) := by simp only [q11EdgeS005G007082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (488023308495505625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (488023308495505625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (238166749634899452735740824406640625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16822677006531227 : Int) * (16822677006531227 : Int) * (238166749634899452735740824406640625 : Int) = (283002461666074444512014926125529 : Int) * 488023308495505625 * 488023308495505625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P07U * q11EdgeS005G007082P07U) = N3.frac (283002461666074444512014926125529) (238166749634899452735740824406640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P07U ^ 2) = (q11EdgeS005G007082P07U * q11EdgeS005G007082P07U) := pow_two q11EdgeS005G007082P07U
  have hBridge8 : (q11EdgeS005G007082P07U ^ 2) = N3.frac (283002461666074444512014926125529) (238166749634899452735740824406640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (609706879065342599003496510481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (893789427400000 : Int) * (893789427400000 : Int) * (609706879065342599003496510481 : Int) = (798859540532019870760000000000 : Int) * 780837293592809 * 780837293592809 := by decide +kernel
  have hBridge14 : (q11EdgeS005G007082Y * q11EdgeS005G007082Y) = N3.frac (798859540532019870760000000000) (609706879065342599003496510481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G007082Y ^ 2) = (q11EdgeS005G007082Y * q11EdgeS005G007082Y) := pow_two q11EdgeS005G007082Y
  have hBridge16 : (q11EdgeS005G007082Y ^ 2) = N3.frac (798859540532019870760000000000) (609706879065342599003496510481) := hBridge15.trans hBridge14
  have hInt17 : (238166749634899452735740824406640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (609706879065342599003496510481 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (238166749634899452735740824406640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((283002461666074444512014926125529 : Int) * 609706879065342599003496510481 + (798859540532019870760000000000 : Int) * 238166749634899452735740824406640625) * (238166749634899452735740824406640625 : Int) = (312337510481986336460137014926125529 : Int) * 238166749634899452735740824406640625 * 609706879065342599003496510481 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G007082P07U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = N3.frac (312337510481986336460137014926125529) (238166749634899452735740824406640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082P07LogArgument = N3.frac (312337510481986336460137014926125529) (238166749634899452735740824406640625) := by simp only [q11EdgeS005G007082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (238166749634899452735740824406640625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (238166749634899452735740824406640625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (312337510481986336460137014926125529 : Int) * 238166749634899452735740824406640625 = (312337510481986336460137014926125529 : Int) * 238166749634899452735740824406640625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G007082P07U ^ 2) + (q11EdgeS005G007082Y ^ 2)) = q11EdgeS005G007082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G007082P07AtanArgument_exact : q11EdgeS005G007082P07U / q11EdgeS005G007082Y = q11EdgeS005G007082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G007082P07U = N3.frac (16822677006531227) (488023308495505625) := by simp only [q11EdgeS005G007082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (488023308495505625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (558618392125000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (893789427400000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (16822677006531227 : Int) * 780837293592809 * (558618392125000000 : Int) = (16822677006531227 : Int) * 488023308495505625 * (893789427400000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P07U / q11EdgeS005G007082Y) = N3.frac (16822677006531227) (558618392125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G007082P07AtanArgument = N3.frac (16822677006531227) (558618392125000000) := by simp only [q11EdgeS005G007082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (558618392125000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (558618392125000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (16822677006531227 : Int) * 558618392125000000 = (16822677006531227 : Int) * 558618392125000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P07U / q11EdgeS005G007082Y) = q11EdgeS005G007082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G007082P07LogK : Int := 0
def q11EdgeS005G007082P07LogDown : Rat := ((1441925563043 : Rat) / 1099511627776)
def q11EdgeS005G007082P07LogUp : Rat := ((360481390761 : Rat) / 274877906944)
def q11EdgeS005G007082P07LogY : Rat := ((342413935267 : Rat) / 2541437190819)
theorem q11EdgeS005G007082P07LogK_exact : logRed q11EdgeS005G007082P07LogArgument = q11EdgeS005G007082P07LogK := by
  have hBridge1 : q11EdgeS005G007082P07LogArgument = N3.frac (312337510481986336460137014926125529) (238166749634899452735740824406640625) := by simp only [q11EdgeS005G007082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (238166749634899452735740824406640625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-107729260523873261654008360811518431 : Int) * 312337510481986336460137014926125529 + (141278701118744882756683075786800520 : Int) * 238166749634899452735740824406640625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G007082P07LogArgument.num = (312337510481986336460137014926125529 : Int) ∧ q11EdgeS005G007082P07LogArgument.den = (238166749634899452735740824406640625 : Nat) := N3.canonical hInt2 (-107729260523873261654008360811518431) (141278701118744882756683075786800520) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 117 ≤ 312337510481986336460137014926125529 := by decide +kernel
  have hInt6 : (312337510481986336460137014926125529 : Nat) < 2 ^ (117 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 312337510481986336460137014926125529 = 117 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 117 ≤ 238166749634899452735740824406640625 := by decide +kernel
  have hInt9 : (238166749634899452735740824406640625 : Nat) < 2 ^ (117 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 238166749634899452735740824406640625 = 117 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (238166749634899452735740824406640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (238166749634899452735740824406640625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (312337510481986336460137014926125529 : Int) * 1 * (238166749634899452735740824406640625 : Int) = (312337510481986336460137014926125529 : Int) * 238166749634899452735740824406640625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P07LogArgument / pow2z (0 : Int)) = N3.frac (312337510481986336460137014926125529) (238166749634899452735740824406640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (238166749634899452735740824406640625 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (312337510481986336460137014926125529 : Int) * 3 ≤ (4 : Int) * 238166749634899452735740824406640625 := by decide +kernel
  have hBridge42 : (q11EdgeS005G007082P07LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (238166749634899452735740824406640625 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 238166749634899452735740824406640625 ≤ (312337510481986336460137014926125529 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G007082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (117 : Int) - 117 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G007082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G007082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 312337510481986336460137014926125529 : Int) - (Nat.log2 238166749634899452735740824406640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G007082P07LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G007082P07LogDown_exact : rdn (q11EdgeS005G007082P07LogArgument / pow2z q11EdgeS005G007082P07LogK) = q11EdgeS005G007082P07LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G007082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P07LogArgument = N3.frac (312337510481986336460137014926125529) (238166749634899452735740824406640625) := by simp only [q11EdgeS005G007082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (238166749634899452735740824406640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (238166749634899452735740824406640625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (312337510481986336460137014926125529 : Int) * 1 * (238166749634899452735740824406640625 : Int) = (312337510481986336460137014926125529 : Int) * 238166749634899452735740824406640625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P07LogArgument / pow2z q11EdgeS005G007082P07LogK) = N3.frac (312337510481986336460137014926125529) (238166749634899452735740824406640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (238166749634899452735740824406640625 : Nat) := by decide +kernel
  have hInt17 : (1441925563043 : Int) * 238166749634899452735740824406640625 ≤ (312337510481986336460137014926125529 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (312337510481986336460137014926125529 : Int) * 1099511627776 < ((1441925563043 : Int)+1) * 238166749634899452735740824406640625 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G007082P07LogArgument / pow2z q11EdgeS005G007082P07LogK)) = N3.frac (1441925563043) 1099511627776 := root129_rdn_cert (1441925563043 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P07LogDown = N3.frac (1441925563043) (1099511627776) := by simp only [q11EdgeS005G007082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1441925563043 : Int) * 1099511627776 = (1441925563043 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G007082P07LogArgument / pow2z q11EdgeS005G007082P07LogK)) = q11EdgeS005G007082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P07LogUp_exact : rup (q11EdgeS005G007082P07LogArgument / pow2z q11EdgeS005G007082P07LogK) = q11EdgeS005G007082P07LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G007082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G007082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G007082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P07LogArgument = N3.frac (312337510481986336460137014926125529) (238166749634899452735740824406640625) := by simp only [q11EdgeS005G007082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (238166749634899452735740824406640625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (238166749634899452735740824406640625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (312337510481986336460137014926125529 : Int) * 1 * (238166749634899452735740824406640625 : Int) = (312337510481986336460137014926125529 : Int) * 238166749634899452735740824406640625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P07LogArgument / pow2z q11EdgeS005G007082P07LogK) = N3.frac (312337510481986336460137014926125529) (238166749634899452735740824406640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (238166749634899452735740824406640625 : Nat) := by decide +kernel
  have hInt17 : ((1441925563044 : Int)-1) * 238166749634899452735740824406640625 < (312337510481986336460137014926125529 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (312337510481986336460137014926125529 : Int) * 1099511627776 ≤ (1441925563044 : Int) * 238166749634899452735740824406640625 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G007082P07LogArgument / pow2z q11EdgeS005G007082P07LogK)) = N3.frac (1441925563044) 1099511627776 := root129_rup_cert (1441925563044 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G007082P07LogUp = N3.frac (360481390761) (274877906944) := by simp only [q11EdgeS005G007082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1441925563044 : Int) * 274877906944 = (360481390761 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G007082P07LogArgument / pow2z q11EdgeS005G007082P07LogK)) = q11EdgeS005G007082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G007082P07LogY_exact : logCoordinate q11EdgeS005G007082P07LogDown = q11EdgeS005G007082P07LogY := by
  have hBridge1 : q11EdgeS005G007082P07LogDown = N3.frac (1441925563043) (1099511627776) := by simp only [q11EdgeS005G007082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1441925563043 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (342413935267 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G007082P07LogDown - (1 : Rat)) = N3.frac (342413935267) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1441925563043 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2541437190819 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G007082P07LogDown + (1 : Rat)) = N3.frac (2541437190819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (342413935267 : Int) * 1099511627776 * (2541437190819 : Int) = (342413935267 : Int) * 1099511627776 * (2541437190819 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G007082P07LogDown - (1 : Rat)) / (q11EdgeS005G007082P07LogDown + (1 : Rat))) = N3.frac (342413935267) (2541437190819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G007082P07LogDown = ((q11EdgeS005G007082P07LogDown - (1 : Rat)) / (q11EdgeS005G007082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G007082P07LogDown = N3.frac (342413935267) (2541437190819) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G007082P07LogY = N3.frac (342413935267) (2541437190819) := by simp only [q11EdgeS005G007082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (342413935267 : Int) * 2541437190819 = (342413935267 : Int) * 2541437190819 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G007082P07LogDown = q11EdgeS005G007082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G007082P07LogH0 : Rat := ((4354149474197043873872335022908811641743123941312117509012024228533724259628884234546127933355264210662126582335884153824512492 : Rat) / 4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385)
def q11EdgeS005G007082P07LogH1 : Rat := ((225808708826264935149701554769646813659893039130635523500779351488916048760243681180692706115087341163 : Rat) / 670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785)
def q11EdgeS005G007082P07LogH2 : Rat := ((21020432869236675604933239311766650596363107969386496019599906170896012610912 : Rat) / 103737795693883333848488161507872157685182310196798165913485527029374440716185)
def q11EdgeS005G007082P07LogH3 : Rat := ((465466963122647947407250415054201553989525854787815 : Rat) / 3212241948087758199053884203696861412697727145252317)
def q11EdgeS005G007082P07LogH4 : Rat := ((8011462074582552421561108 : Rat) / 71047932943657672396798371)
def q11EdgeS005G007082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P07LogP1 : Rat := ((117247303065033266361289 : Rat) / 6458902994877970217890761)
def q11EdgeS005G007082P07LogP2 : Rat := ((13746930076023759176512843440752363410277741521 : Rat) / 41717427897243612974725768879180018346723729159121)
def q11EdgeS005G007082P07LogP3 : Rat := ((1611790476837378492651699811372103529752900057923607985350272542380569 : Rat) / 269448819984112555450618601319148461519954052459216015359702667608764781081)
def q11EdgeS005G007082P07LogP4 : Rat := ((188978086515086597252371365090384545717059595200861992210839880727245697695753433572487393441 : Rat) / 1740343790361719656024851240411612577831882757116799596499156607145894866359595650363493989737492641)
def q11EdgeS005G007082P07LogP5 : Rat := ((22157170982284434576070096502373396969623528953619451392048708839372943023785777213033192873191104824265606194905449 : Rat) / 11240711719684589446116273705038878034783660748637947646752895081065496639209272531776953168851729221169325610847231779389801)
def q11EdgeS005G007082P07LogP6 : Rat := ((2597868541223663935227694222316738797675039546849395860115057353326129721600925072723914302492944006706521890845445728432677506217628763761 : Rat) / 72602666590830693626959911685299661436921378375067601690305498199233574476556270398900441527469263187621606295636873189589944461608244738597855528561)
theorem q11EdgeS005G007082P07LogH6_exact : hsum (q11EdgeS005G007082P07LogY ^ 2) 6 0 = q11EdgeS005G007082P07LogH6 := by
  have hBridge1 : q11EdgeS005G007082P07LogY = N3.frac (342413935267) (2541437190819) := by simp only [q11EdgeS005G007082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (342413935267 : Int) * (342413935267 : Int) * (6458902994877970217890761 : Int) = (117247303065033266361289 : Int) * 2541437190819 * 2541437190819 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) = N3.frac (117247303065033266361289) (6458902994877970217890761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P07LogY ^ 2) = (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) := pow_two q11EdgeS005G007082P07LogY
  have hBridge8 : (q11EdgeS005G007082P07LogY ^ 2) = N3.frac (117247303065033266361289) (6458902994877970217890761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G007082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G007082P07LogH5_exact : hsum (q11EdgeS005G007082P07LogY ^ 2) 5 1 = q11EdgeS005G007082P07LogH5 := by
  have hBridge1 : q11EdgeS005G007082P07LogY = N3.frac (342413935267) (2541437190819) := by simp only [q11EdgeS005G007082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (342413935267 : Int) * (342413935267 : Int) * (6458902994877970217890761 : Int) = (117247303065033266361289 : Int) * 2541437190819 * 2541437190819 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) = N3.frac (117247303065033266361289) (6458902994877970217890761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P07LogY ^ 2) = (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) := pow_two q11EdgeS005G007082P07LogY
  have hBridge8 : (q11EdgeS005G007082P07LogY ^ 2) = N3.frac (117247303065033266361289) (6458902994877970217890761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117247303065033266361289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6458902994877970217890761 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH6)) = q11EdgeS005G007082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P07LogY ^ 2) 5 0 q11EdgeS005G007082P07LogH6 q11EdgeS005G007082P07LogH5 q11EdgeS005G007082P07LogH6_exact hBridge32
theorem q11EdgeS005G007082P07LogH4_exact : hsum (q11EdgeS005G007082P07LogY ^ 2) 4 2 = q11EdgeS005G007082P07LogH4 := by
  have hBridge1 : q11EdgeS005G007082P07LogY = N3.frac (342413935267) (2541437190819) := by simp only [q11EdgeS005G007082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (342413935267 : Int) * (342413935267 : Int) * (6458902994877970217890761 : Int) = (117247303065033266361289 : Int) * 2541437190819 * 2541437190819 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) = N3.frac (117247303065033266361289) (6458902994877970217890761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P07LogY ^ 2) = (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) := pow_two q11EdgeS005G007082P07LogY
  have hBridge8 : (q11EdgeS005G007082P07LogY ^ 2) = N3.frac (117247303065033266361289) (6458902994877970217890761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P07LogH4 = N3.frac (8011462074582552421561108) (71047932943657672396798371) := by simp only [q11EdgeS005G007082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71047932943657672396798371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117247303065033266361289 : Int) * (1 : Int) * (71047932943657672396798371 : Int) = (117247303065033266361289 : Int) * 6458902994877970217890761 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH5) = N3.frac (117247303065033266361289) (71047932943657672396798371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71047932943657672396798371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (71047932943657672396798371 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71047932943657672396798371 + (117247303065033266361289 : Int) * 9) * (71047932943657672396798371 : Int) = (8011462074582552421561108 : Int) * 9 * 71047932943657672396798371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH5)) = N3.frac (8011462074582552421561108) (71047932943657672396798371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71047932943657672396798371 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (71047932943657672396798371 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8011462074582552421561108 : Int) * 71047932943657672396798371 = (8011462074582552421561108 : Int) * 71047932943657672396798371 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH5)) = q11EdgeS005G007082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P07LogY ^ 2) 4 1 q11EdgeS005G007082P07LogH5 q11EdgeS005G007082P07LogH4 q11EdgeS005G007082P07LogH5_exact hBridge32
theorem q11EdgeS005G007082P07LogH3_exact : hsum (q11EdgeS005G007082P07LogY ^ 2) 3 3 = q11EdgeS005G007082P07LogH3 := by
  have hBridge1 : q11EdgeS005G007082P07LogY = N3.frac (342413935267) (2541437190819) := by simp only [q11EdgeS005G007082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (342413935267 : Int) * (342413935267 : Int) * (6458902994877970217890761 : Int) = (117247303065033266361289 : Int) * 2541437190819 * 2541437190819 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) = N3.frac (117247303065033266361289) (6458902994877970217890761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P07LogY ^ 2) = (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) := pow_two q11EdgeS005G007082P07LogY
  have hBridge8 : (q11EdgeS005G007082P07LogY ^ 2) = N3.frac (117247303065033266361289) (6458902994877970217890761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P07LogH3 = N3.frac (465466963122647947407250415054201553989525854787815) (3212241948087758199053884203696861412697727145252317) := by simp only [q11EdgeS005G007082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P07LogH4 = N3.frac (8011462074582552421561108) (71047932943657672396798371) := by simp only [q11EdgeS005G007082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (71047932943657672396798371 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (458891706869679742721983457670980201813961020750331 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117247303065033266361289 : Int) * (8011462074582552421561108 : Int) * (458891706869679742721983457670980201813961020750331 : Int) = (939322321852600669323851054745907453652119148212 : Int) * 6458902994877970217890761 * 71047932943657672396798371 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH4) = N3.frac (939322321852600669323851054745907453652119148212) (458891706869679742721983457670980201813961020750331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (458891706869679742721983457670980201813961020750331 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3212241948087758199053884203696861412697727145252317 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 458891706869679742721983457670980201813961020750331 + (939322321852600669323851054745907453652119148212 : Int) * 7) * (3212241948087758199053884203696861412697727145252317 : Int) = (465466963122647947407250415054201553989525854787815 : Int) * 7 * 458891706869679742721983457670980201813961020750331 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH4)) = N3.frac (465466963122647947407250415054201553989525854787815) (3212241948087758199053884203696861412697727145252317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3212241948087758199053884203696861412697727145252317 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3212241948087758199053884203696861412697727145252317 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (465466963122647947407250415054201553989525854787815 : Int) * 3212241948087758199053884203696861412697727145252317 = (465466963122647947407250415054201553989525854787815 : Int) * 3212241948087758199053884203696861412697727145252317 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH4)) = q11EdgeS005G007082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P07LogY ^ 2) 3 2 q11EdgeS005G007082P07LogH4 q11EdgeS005G007082P07LogH3 q11EdgeS005G007082P07LogH4_exact hBridge32
theorem q11EdgeS005G007082P07LogH2_exact : hsum (q11EdgeS005G007082P07LogY ^ 2) 2 4 = q11EdgeS005G007082P07LogH2 := by
  have hBridge1 : q11EdgeS005G007082P07LogY = N3.frac (342413935267) (2541437190819) := by simp only [q11EdgeS005G007082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (342413935267 : Int) * (342413935267 : Int) * (6458902994877970217890761 : Int) = (117247303065033266361289 : Int) * 2541437190819 * 2541437190819 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) = N3.frac (117247303065033266361289) (6458902994877970217890761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P07LogY ^ 2) = (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) := pow_two q11EdgeS005G007082P07LogY
  have hBridge8 : (q11EdgeS005G007082P07LogY ^ 2) = N3.frac (117247303065033266361289) (6458902994877970217890761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P07LogH2 = N3.frac (21020432869236675604933239311766650596363107969386496019599906170896012610912) (103737795693883333848488161507872157685182310196798165913485527029374440716185) := by simp only [q11EdgeS005G007082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P07LogH3 = N3.frac (465466963122647947407250415054201553989525854787815) (3212241948087758199053884203696861412697727145252317) := by simp only [q11EdgeS005G007082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3212241948087758199053884203696861412697727145252317 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20747559138776666769697632301574431537036462039359633182697105405874888143237 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117247303065033266361289 : Int) * (465466963122647947407250415054201553989525854787815 : Int) * (20747559138776666769697632301574431537036462039359633182697105405874888143237 : Int) = (54574746092001767047121402038443811865329186005372567380560153004224893535 : Int) * 6458902994877970217890761 * 3212241948087758199053884203696861412697727145252317 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH3) = N3.frac (54574746092001767047121402038443811865329186005372567380560153004224893535) (20747559138776666769697632301574431537036462039359633182697105405874888143237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20747559138776666769697632301574431537036462039359633182697105405874888143237 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (103737795693883333848488161507872157685182310196798165913485527029374440716185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20747559138776666769697632301574431537036462039359633182697105405874888143237 + (54574746092001767047121402038443811865329186005372567380560153004224893535 : Int) * 5) * (103737795693883333848488161507872157685182310196798165913485527029374440716185 : Int) = (21020432869236675604933239311766650596363107969386496019599906170896012610912 : Int) * 5 * 20747559138776666769697632301574431537036462039359633182697105405874888143237 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH3)) = N3.frac (21020432869236675604933239311766650596363107969386496019599906170896012610912) (103737795693883333848488161507872157685182310196798165913485527029374440716185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103737795693883333848488161507872157685182310196798165913485527029374440716185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (103737795693883333848488161507872157685182310196798165913485527029374440716185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21020432869236675604933239311766650596363107969386496019599906170896012610912 : Int) * 103737795693883333848488161507872157685182310196798165913485527029374440716185 = (21020432869236675604933239311766650596363107969386496019599906170896012610912 : Int) * 103737795693883333848488161507872157685182310196798165913485527029374440716185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH3)) = q11EdgeS005G007082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P07LogY ^ 2) 2 3 q11EdgeS005G007082P07LogH3 q11EdgeS005G007082P07LogH2 q11EdgeS005G007082P07LogH3_exact hBridge32
theorem q11EdgeS005G007082P07LogH1_exact : hsum (q11EdgeS005G007082P07LogY ^ 2) 1 5 = q11EdgeS005G007082P07LogH1 := by
  have hBridge1 : q11EdgeS005G007082P07LogY = N3.frac (342413935267) (2541437190819) := by simp only [q11EdgeS005G007082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (342413935267 : Int) * (342413935267 : Int) * (6458902994877970217890761 : Int) = (117247303065033266361289 : Int) * 2541437190819 * 2541437190819 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) = N3.frac (117247303065033266361289) (6458902994877970217890761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P07LogY ^ 2) = (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) := pow_two q11EdgeS005G007082P07LogY
  have hBridge8 : (q11EdgeS005G007082P07LogY ^ 2) = N3.frac (117247303065033266361289) (6458902994877970217890761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P07LogH1 = N3.frac (225808708826264935149701554769646813659893039130635523500779351488916048760243681180692706115087341163) (670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785) := by simp only [q11EdgeS005G007082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P07LogH2 = N3.frac (21020432869236675604933239311766650596363107969386496019599906170896012610912) (103737795693883333848488161507872157685182310196798165913485527029374440716185) := by simp only [q11EdgeS005G007082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (103737795693883333848488161507872157685182310196798165913485527029374440716185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117247303065033266361289 : Int) * (21020432869236675604933239311766650596363107969386496019599906170896012610912 : Int) * (670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785 : Int) = (2464589063177579293178978916823199504801418633979575283387586905192874244095572717377644098775785568 : Int) * 6458902994877970217890761 * 103737795693883333848488161507872157685182310196798165913485527029374440716185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH2) = N3.frac (2464589063177579293178978916823199504801418633979575283387586905192874244095572717377644098775785568) (670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785 + (2464589063177579293178978916823199504801418633979575283387586905192874244095572717377644098775785568 : Int) * 3) * (670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785 : Int) = (225808708826264935149701554769646813659893039130635523500779351488916048760243681180692706115087341163 : Int) * 3 * 670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH2)) = N3.frac (225808708826264935149701554769646813659893039130635523500779351488916048760243681180692706115087341163) (670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (225808708826264935149701554769646813659893039130635523500779351488916048760243681180692706115087341163 : Int) * 670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785 = (225808708826264935149701554769646813659893039130635523500779351488916048760243681180692706115087341163 : Int) * 670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH2)) = q11EdgeS005G007082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P07LogY ^ 2) 1 4 q11EdgeS005G007082P07LogH2 q11EdgeS005G007082P07LogH1 q11EdgeS005G007082P07LogH2_exact hBridge32
theorem q11EdgeS005G007082P07LogH0_exact : hsum (q11EdgeS005G007082P07LogY ^ 2) 0 6 = q11EdgeS005G007082P07LogH0 := by
  have hBridge1 : q11EdgeS005G007082P07LogY = N3.frac (342413935267) (2541437190819) := by simp only [q11EdgeS005G007082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (342413935267 : Int) * (342413935267 : Int) * (6458902994877970217890761 : Int) = (117247303065033266361289 : Int) * 2541437190819 * 2541437190819 := by decide +kernel
  have hBridge6 : (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) = N3.frac (117247303065033266361289) (6458902994877970217890761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P07LogY ^ 2) = (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) := pow_two q11EdgeS005G007082P07LogY
  have hBridge8 : (q11EdgeS005G007082P07LogY ^ 2) = N3.frac (117247303065033266361289) (6458902994877970217890761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G007082P07LogH0 = N3.frac (4354149474197043873872335022908811641743123941312117509012024228533724259628884234546127933355264210662126582335884153824512492) (4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385) := by simp only [q11EdgeS005G007082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G007082P07LogH1 = N3.frac (225808708826264935149701554769646813659893039130635523500779351488916048760243681180692706115087341163) (670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785) := by simp only [q11EdgeS005G007082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117247303065033266361289 : Int) * (225808708826264935149701554769646813659893039130635523500779351488916048760243681180692706115087341163 : Int) * (4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385 : Int) = (26475462118476937117569646468843598351414553086507665012159622323508053533314309812000963347348460511936222159699918759439107 : Int) * 6458902994877970217890761 * 670032359289262067569567727558470842465274861489967844652175293751169523548444325389945186048934666785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH1) = N3.frac (26475462118476937117569646468843598351414553086507665012159622323508053533314309812000963347348460511936222159699918759439107) (4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385 + (26475462118476937117569646468843598351414553086507665012159622323508053533314309812000963347348460511936222159699918759439107 : Int) * 1) * (4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385 : Int) = (4354149474197043873872335022908811641743123941312117509012024228533724259628884234546127933355264210662126582335884153824512492 : Int) * 1 * 4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH1)) = N3.frac (4354149474197043873872335022908811641743123941312117509012024228533724259628884234546127933355264210662126582335884153824512492) (4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4354149474197043873872335022908811641743123941312117509012024228533724259628884234546127933355264210662126582335884153824512492 : Int) * 4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385 = (4354149474197043873872335022908811641743123941312117509012024228533724259628884234546127933355264210662126582335884153824512492 : Int) * 4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G007082P07LogY ^ 2) * q11EdgeS005G007082P07LogH1)) = q11EdgeS005G007082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G007082P07LogY ^ 2) 0 5 q11EdgeS005G007082P07LogH1 q11EdgeS005G007082P07LogH0 q11EdgeS005G007082P07LogH1_exact hBridge32
theorem q11EdgeS005G007082P07LogP0_exact : (q11EdgeS005G007082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P07LogP0 := by
  have hBridge1 : q11EdgeS005G007082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G007082P07LogP1_exact : (q11EdgeS005G007082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P07LogP1 := by
  have hBridge1 : q11EdgeS005G007082P07LogP1 = N3.frac (117247303065033266361289) (6458902994877970217890761) := by simp only [q11EdgeS005G007082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P07LogY = N3.frac (342413935267) (2541437190819) := by simp only [q11EdgeS005G007082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (342413935267 : Int) * (342413935267 : Int) * (6458902994877970217890761 : Int) = (117247303065033266361289 : Int) * 2541437190819 * 2541437190819 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) = N3.frac (117247303065033266361289) (6458902994877970217890761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P07LogY ^ 2) = (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) := pow_two q11EdgeS005G007082P07LogY
  have hBridge10 : (q11EdgeS005G007082P07LogY ^ 2) = N3.frac (117247303065033266361289) (6458902994877970217890761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (117247303065033266361289 : Int) * (6458902994877970217890761 : Int) = (117247303065033266361289 : Int) * 1 * 6458902994877970217890761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P07LogP0 * (q11EdgeS005G007082P07LogY ^ 2)) = N3.frac (117247303065033266361289) (6458902994877970217890761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (117247303065033266361289 : Int) * 6458902994877970217890761 = (117247303065033266361289 : Int) * 6458902994877970217890761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P07LogP0 * (q11EdgeS005G007082P07LogY ^ 2)) = q11EdgeS005G007082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P07LogY ^ 2) 0 q11EdgeS005G007082P07LogP0 q11EdgeS005G007082P07LogP1 q11EdgeS005G007082P07LogP0_exact hBridge19
theorem q11EdgeS005G007082P07LogP2_exact : (q11EdgeS005G007082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P07LogP2 := by
  have hBridge1 : q11EdgeS005G007082P07LogP2 = N3.frac (13746930076023759176512843440752363410277741521) (41717427897243612974725768879180018346723729159121) := by simp only [q11EdgeS005G007082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P07LogP1 = N3.frac (117247303065033266361289) (6458902994877970217890761) := by simp only [q11EdgeS005G007082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P07LogY = N3.frac (342413935267) (2541437190819) := by simp only [q11EdgeS005G007082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (342413935267 : Int) * (342413935267 : Int) * (6458902994877970217890761 : Int) = (117247303065033266361289 : Int) * 2541437190819 * 2541437190819 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) = N3.frac (117247303065033266361289) (6458902994877970217890761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P07LogY ^ 2) = (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) := pow_two q11EdgeS005G007082P07LogY
  have hBridge10 : (q11EdgeS005G007082P07LogY ^ 2) = N3.frac (117247303065033266361289) (6458902994877970217890761) := hBridge9.trans hBridge8
  have hInt11 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (41717427897243612974725768879180018346723729159121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (117247303065033266361289 : Int) * (117247303065033266361289 : Int) * (41717427897243612974725768879180018346723729159121 : Int) = (13746930076023759176512843440752363410277741521 : Int) * 6458902994877970217890761 * 6458902994877970217890761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P07LogP1 * (q11EdgeS005G007082P07LogY ^ 2)) = N3.frac (13746930076023759176512843440752363410277741521) (41717427897243612974725768879180018346723729159121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41717427897243612974725768879180018346723729159121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (41717427897243612974725768879180018346723729159121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13746930076023759176512843440752363410277741521 : Int) * 41717427897243612974725768879180018346723729159121 = (13746930076023759176512843440752363410277741521 : Int) * 41717427897243612974725768879180018346723729159121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P07LogP1 * (q11EdgeS005G007082P07LogY ^ 2)) = q11EdgeS005G007082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P07LogY ^ 2) 1 q11EdgeS005G007082P07LogP1 q11EdgeS005G007082P07LogP2 q11EdgeS005G007082P07LogP1_exact hBridge19
theorem q11EdgeS005G007082P07LogP3_exact : (q11EdgeS005G007082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P07LogP3 := by
  have hBridge1 : q11EdgeS005G007082P07LogP3 = N3.frac (1611790476837378492651699811372103529752900057923607985350272542380569) (269448819984112555450618601319148461519954052459216015359702667608764781081) := by simp only [q11EdgeS005G007082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P07LogP2 = N3.frac (13746930076023759176512843440752363410277741521) (41717427897243612974725768879180018346723729159121) := by simp only [q11EdgeS005G007082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P07LogY = N3.frac (342413935267) (2541437190819) := by simp only [q11EdgeS005G007082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (342413935267 : Int) * (342413935267 : Int) * (6458902994877970217890761 : Int) = (117247303065033266361289 : Int) * 2541437190819 * 2541437190819 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) = N3.frac (117247303065033266361289) (6458902994877970217890761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P07LogY ^ 2) = (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) := pow_two q11EdgeS005G007082P07LogY
  have hBridge10 : (q11EdgeS005G007082P07LogY ^ 2) = N3.frac (117247303065033266361289) (6458902994877970217890761) := hBridge9.trans hBridge8
  have hInt11 : (41717427897243612974725768879180018346723729159121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (269448819984112555450618601319148461519954052459216015359702667608764781081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13746930076023759176512843440752363410277741521 : Int) * (117247303065033266361289 : Int) * (269448819984112555450618601319148461519954052459216015359702667608764781081 : Int) = (1611790476837378492651699811372103529752900057923607985350272542380569 : Int) * 41717427897243612974725768879180018346723729159121 * 6458902994877970217890761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P07LogP2 * (q11EdgeS005G007082P07LogY ^ 2)) = N3.frac (1611790476837378492651699811372103529752900057923607985350272542380569) (269448819984112555450618601319148461519954052459216015359702667608764781081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (269448819984112555450618601319148461519954052459216015359702667608764781081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (269448819984112555450618601319148461519954052459216015359702667608764781081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1611790476837378492651699811372103529752900057923607985350272542380569 : Int) * 269448819984112555450618601319148461519954052459216015359702667608764781081 = (1611790476837378492651699811372103529752900057923607985350272542380569 : Int) * 269448819984112555450618601319148461519954052459216015359702667608764781081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P07LogP2 * (q11EdgeS005G007082P07LogY ^ 2)) = q11EdgeS005G007082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P07LogY ^ 2) 2 q11EdgeS005G007082P07LogP2 q11EdgeS005G007082P07LogP3 q11EdgeS005G007082P07LogP2_exact hBridge19
theorem q11EdgeS005G007082P07LogP4_exact : (q11EdgeS005G007082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P07LogP4 := by
  have hBridge1 : q11EdgeS005G007082P07LogP4 = N3.frac (188978086515086597252371365090384545717059595200861992210839880727245697695753433572487393441) (1740343790361719656024851240411612577831882757116799596499156607145894866359595650363493989737492641) := by simp only [q11EdgeS005G007082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P07LogP3 = N3.frac (1611790476837378492651699811372103529752900057923607985350272542380569) (269448819984112555450618601319148461519954052459216015359702667608764781081) := by simp only [q11EdgeS005G007082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P07LogY = N3.frac (342413935267) (2541437190819) := by simp only [q11EdgeS005G007082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (342413935267 : Int) * (342413935267 : Int) * (6458902994877970217890761 : Int) = (117247303065033266361289 : Int) * 2541437190819 * 2541437190819 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) = N3.frac (117247303065033266361289) (6458902994877970217890761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P07LogY ^ 2) = (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) := pow_two q11EdgeS005G007082P07LogY
  have hBridge10 : (q11EdgeS005G007082P07LogY ^ 2) = N3.frac (117247303065033266361289) (6458902994877970217890761) := hBridge9.trans hBridge8
  have hInt11 : (269448819984112555450618601319148461519954052459216015359702667608764781081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1740343790361719656024851240411612577831882757116799596499156607145894866359595650363493989737492641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1611790476837378492651699811372103529752900057923607985350272542380569 : Int) * (117247303065033266361289 : Int) * (1740343790361719656024851240411612577831882757116799596499156607145894866359595650363493989737492641 : Int) = (188978086515086597252371365090384545717059595200861992210839880727245697695753433572487393441 : Int) * 269448819984112555450618601319148461519954052459216015359702667608764781081 * 6458902994877970217890761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P07LogP3 * (q11EdgeS005G007082P07LogY ^ 2)) = N3.frac (188978086515086597252371365090384545717059595200861992210839880727245697695753433572487393441) (1740343790361719656024851240411612577831882757116799596499156607145894866359595650363493989737492641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1740343790361719656024851240411612577831882757116799596499156607145894866359595650363493989737492641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1740343790361719656024851240411612577831882757116799596499156607145894866359595650363493989737492641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (188978086515086597252371365090384545717059595200861992210839880727245697695753433572487393441 : Int) * 1740343790361719656024851240411612577831882757116799596499156607145894866359595650363493989737492641 = (188978086515086597252371365090384545717059595200861992210839880727245697695753433572487393441 : Int) * 1740343790361719656024851240411612577831882757116799596499156607145894866359595650363493989737492641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P07LogP3 * (q11EdgeS005G007082P07LogY ^ 2)) = q11EdgeS005G007082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P07LogY ^ 2) 3 q11EdgeS005G007082P07LogP3 q11EdgeS005G007082P07LogP4 q11EdgeS005G007082P07LogP3_exact hBridge19
theorem q11EdgeS005G007082P07LogP5_exact : (q11EdgeS005G007082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P07LogP5 := by
  have hBridge1 : q11EdgeS005G007082P07LogP5 = N3.frac (22157170982284434576070096502373396969623528953619451392048708839372943023785777213033192873191104824265606194905449) (11240711719684589446116273705038878034783660748637947646752895081065496639209272531776953168851729221169325610847231779389801) := by simp only [q11EdgeS005G007082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P07LogP4 = N3.frac (188978086515086597252371365090384545717059595200861992210839880727245697695753433572487393441) (1740343790361719656024851240411612577831882757116799596499156607145894866359595650363493989737492641) := by simp only [q11EdgeS005G007082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P07LogY = N3.frac (342413935267) (2541437190819) := by simp only [q11EdgeS005G007082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (342413935267 : Int) * (342413935267 : Int) * (6458902994877970217890761 : Int) = (117247303065033266361289 : Int) * 2541437190819 * 2541437190819 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) = N3.frac (117247303065033266361289) (6458902994877970217890761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P07LogY ^ 2) = (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) := pow_two q11EdgeS005G007082P07LogY
  have hBridge10 : (q11EdgeS005G007082P07LogY ^ 2) = N3.frac (117247303065033266361289) (6458902994877970217890761) := hBridge9.trans hBridge8
  have hInt11 : (1740343790361719656024851240411612577831882757116799596499156607145894866359595650363493989737492641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11240711719684589446116273705038878034783660748637947646752895081065496639209272531776953168851729221169325610847231779389801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (188978086515086597252371365090384545717059595200861992210839880727245697695753433572487393441 : Int) * (117247303065033266361289 : Int) * (11240711719684589446116273705038878034783660748637947646752895081065496639209272531776953168851729221169325610847231779389801 : Int) = (22157170982284434576070096502373396969623528953619451392048708839372943023785777213033192873191104824265606194905449 : Int) * 1740343790361719656024851240411612577831882757116799596499156607145894866359595650363493989737492641 * 6458902994877970217890761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P07LogP4 * (q11EdgeS005G007082P07LogY ^ 2)) = N3.frac (22157170982284434576070096502373396969623528953619451392048708839372943023785777213033192873191104824265606194905449) (11240711719684589446116273705038878034783660748637947646752895081065496639209272531776953168851729221169325610847231779389801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11240711719684589446116273705038878034783660748637947646752895081065496639209272531776953168851729221169325610847231779389801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11240711719684589446116273705038878034783660748637947646752895081065496639209272531776953168851729221169325610847231779389801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22157170982284434576070096502373396969623528953619451392048708839372943023785777213033192873191104824265606194905449 : Int) * 11240711719684589446116273705038878034783660748637947646752895081065496639209272531776953168851729221169325610847231779389801 = (22157170982284434576070096502373396969623528953619451392048708839372943023785777213033192873191104824265606194905449 : Int) * 11240711719684589446116273705038878034783660748637947646752895081065496639209272531776953168851729221169325610847231779389801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P07LogP4 * (q11EdgeS005G007082P07LogY ^ 2)) = q11EdgeS005G007082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P07LogY ^ 2) 4 q11EdgeS005G007082P07LogP4 q11EdgeS005G007082P07LogP5 q11EdgeS005G007082P07LogP4_exact hBridge19
theorem q11EdgeS005G007082P07LogP6_exact : (q11EdgeS005G007082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P07LogP6 := by
  have hBridge1 : q11EdgeS005G007082P07LogP6 = N3.frac (2597868541223663935227694222316738797675039546849395860115057353326129721600925072723914302492944006706521890845445728432677506217628763761) (72602666590830693626959911685299661436921378375067601690305498199233574476556270398900441527469263187621606295636873189589944461608244738597855528561) := by simp only [q11EdgeS005G007082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082P07LogP5 = N3.frac (22157170982284434576070096502373396969623528953619451392048708839372943023785777213033192873191104824265606194905449) (11240711719684589446116273705038878034783660748637947646752895081065496639209272531776953168851729221169325610847231779389801) := by simp only [q11EdgeS005G007082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P07LogY = N3.frac (342413935267) (2541437190819) := by simp only [q11EdgeS005G007082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (342413935267 : Int) * (342413935267 : Int) * (6458902994877970217890761 : Int) = (117247303065033266361289 : Int) * 2541437190819 * 2541437190819 := by decide +kernel
  have hBridge8 : (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) = N3.frac (117247303065033266361289) (6458902994877970217890761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P07LogY ^ 2) = (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) := pow_two q11EdgeS005G007082P07LogY
  have hBridge10 : (q11EdgeS005G007082P07LogY ^ 2) = N3.frac (117247303065033266361289) (6458902994877970217890761) := hBridge9.trans hBridge8
  have hInt11 : (11240711719684589446116273705038878034783660748637947646752895081065496639209272531776953168851729221169325610847231779389801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (72602666590830693626959911685299661436921378375067601690305498199233574476556270398900441527469263187621606295636873189589944461608244738597855528561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22157170982284434576070096502373396969623528953619451392048708839372943023785777213033192873191104824265606194905449 : Int) * (117247303065033266361289 : Int) * (72602666590830693626959911685299661436921378375067601690305498199233574476556270398900441527469263187621606295636873189589944461608244738597855528561 : Int) = (2597868541223663935227694222316738797675039546849395860115057353326129721600925072723914302492944006706521890845445728432677506217628763761 : Int) * 11240711719684589446116273705038878034783660748637947646752895081065496639209272531776953168851729221169325610847231779389801 * 6458902994877970217890761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G007082P07LogP5 * (q11EdgeS005G007082P07LogY ^ 2)) = N3.frac (2597868541223663935227694222316738797675039546849395860115057353326129721600925072723914302492944006706521890845445728432677506217628763761) (72602666590830693626959911685299661436921378375067601690305498199233574476556270398900441527469263187621606295636873189589944461608244738597855528561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72602666590830693626959911685299661436921378375067601690305498199233574476556270398900441527469263187621606295636873189589944461608244738597855528561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (72602666590830693626959911685299661436921378375067601690305498199233574476556270398900441527469263187621606295636873189589944461608244738597855528561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2597868541223663935227694222316738797675039546849395860115057353326129721600925072723914302492944006706521890845445728432677506217628763761 : Int) * 72602666590830693626959911685299661436921378375067601690305498199233574476556270398900441527469263187621606295636873189589944461608244738597855528561 = (2597868541223663935227694222316738797675039546849395860115057353326129721600925072723914302492944006706521890845445728432677506217628763761 : Int) * 72602666590830693626959911685299661436921378375067601690305498199233574476556270398900441527469263187621606295636873189589944461608244738597855528561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G007082P07LogP5 * (q11EdgeS005G007082P07LogY ^ 2)) = q11EdgeS005G007082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P07LogY ^ 2) 5 q11EdgeS005G007082P07LogP5 q11EdgeS005G007082P07LogP6 q11EdgeS005G007082P07LogP5_exact hBridge19
def q11EdgeS005G007082P07LogPositive : QI := ⟨((298092237245 : Rat) / 1099511627776), ((298092237269 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082P07LogPositive_exact : logPos q11EdgeS005G007082P07LogArgument q11EdgeS005G007082P07LogK = q11EdgeS005G007082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G007082P07LogArgument q11EdgeS005G007082P07LogK q11EdgeS005G007082P07LogDown q11EdgeS005G007082P07LogUp q11EdgeS005G007082P07LogY q11EdgeS005G007082P07LogH0 q11EdgeS005G007082P07LogP6 q11EdgeS005G007082P07LogPositive
    q11EdgeS005G007082P07LogDown_exact q11EdgeS005G007082P07LogUp_exact q11EdgeS005G007082P07LogY_exact q11EdgeS005G007082P07LogH0_exact q11EdgeS005G007082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P07LogDown = N3.frac (1441925563043) (1099511627776) := by simp only [q11EdgeS005G007082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P07LogUp = N3.frac (360481390761) (274877906944) := by simp only [q11EdgeS005G007082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P07LogY = N3.frac (342413935267) (2541437190819) := by simp only [q11EdgeS005G007082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G007082P07LogH0 = N3.frac (4354149474197043873872335022908811641743123941312117509012024228533724259628884234546127933355264210662126582335884153824512492) (4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385) := by simp only [q11EdgeS005G007082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082P07LogP6 = N3.frac (2597868541223663935227694222316738797675039546849395860115057353326129721600925072723914302492944006706521890845445728432677506217628763761) (72602666590830693626959911685299661436921378375067601690305498199233574476556270398900441527469263187621606295636873189589944461608244738597855528561) := by simp only [q11EdgeS005G007082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1441925563043 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G007082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2541437190819 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2541437190819 ≤ (342413935267 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G007082P07LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10998511684037344230865284958611037431191557804446522956928128727423237536598153173757082912117381670254924866304255472270374459236483252315 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (342413935267 : Int) * (4354149474197043873872335022908811641743123941312117509012024228533724259628884234546127933355264210662126582335884153824512492 : Int) * (10998511684037344230865284958611037431191557804446522956928128727423237536598153173757082912117381670254924866304255472270374459236483252315 : Int) = (1490921456200548667830880637156434791539726036282805311773540553313782272962992267731314695297409929543343262772519382298877690913520855364 : Int) * 2541437190819 * 4327674012078566936754765376439968043391709388225609843999864606210216206095569924734126970007915750150190360176184235065073385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogH0) = N3.frac (1490921456200548667830880637156434791539726036282805311773540553313782272962992267731314695297409929543343262772519382298877690913520855364) (10998511684037344230865284958611037431191557804446522956928128727423237536598153173757082912117381670254924866304255472270374459236483252315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (10998511684037344230865284958611037431191557804446522956928128727423237536598153173757082912117381670254924866304255472270374459236483252315 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (10998511684037344230865284958611037431191557804446522956928128727423237536598153173757082912117381670254924866304255472270374459236483252315 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (1490921456200548667830880637156434791539726036282805311773540553313782272962992267731314695297409929543343262772519382298877690913520855364 : Int) * (10998511684037344230865284958611037431191557804446522956928128727423237536598153173757082912117381670254924866304255472270374459236483252315 : Int) = (2981842912401097335661761274312869583079452072565610623547081106627564545925984535462629390594819859086686525545038764597755381827041710728 : Int) * 1 * 10998511684037344230865284958611037431191557804446522956928128727423237536598153173757082912117381670254924866304255472270374459236483252315 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogH0)) = N3.frac (2981842912401097335661761274312869583079452072565610623547081106627564545925984535462629390594819859086686525545038764597755381827041710728) (10998511684037344230865284958611037431191557804446522956928128727423237536598153173757082912117381670254924866304255472270374459236483252315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (72602666590830693626959911685299661436921378375067601690305498199233574476556270398900441527469263187621606295636873189589944461608244738597855528561 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (184515117026569221714942244276616303540461252825297180589029621369370438696527186215761302662030253657916824437931779815464404847039884903351570935443676261481459 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (342413935267 : Int) * (2597868541223663935227694222316738797675039546849395860115057353326129721600925072723914302492944006706521890845445728432677506217628763761 : Int) * (184515117026569221714942244276616303540461252825297180589029621369370438696527186215761302662030253657916824437931779815464404847039884903351570935443676261481459 : Int) = (889546390506735383685618170346033705437648401496554047843495035753805729631903889459003659336674385836662600598670893557308496981490125528696289459187 : Int) * 2541437190819 * 72602666590830693626959911685299661436921378375067601690305498199233574476556270398900441527469263187621606295636873189589944461608244738597855528561 := by decide +kernel
  have hBridge31 : (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogP6) = N3.frac (889546390506735383685618170346033705437648401496554047843495035753805729631903889459003659336674385836662600598670893557308496981490125528696289459187) (184515117026569221714942244276616303540461252825297180589029621369370438696527186215761302662030253657916824437931779815464404847039884903351570935443676261481459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2541437190819 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (342413935267 : Int) * (342413935267 : Int) * (6458902994877970217890761 : Int) = (117247303065033266361289 : Int) * 2541437190819 * 2541437190819 := by decide +kernel
  have hBridge36 : (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) = N3.frac (117247303065033266361289) (6458902994877970217890761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G007082P07LogY ^ 2) = (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogY) := pow_two q11EdgeS005G007082P07LogY
  have hBridge38 : (q11EdgeS005G007082P07LogY ^ 2) = N3.frac (117247303065033266361289) (6458902994877970217890761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6458902994877970217890761 - (117247303065033266361289 : Int) * 1) * (6458902994877970217890761 : Int) = (6341655691812936951529472 : Int) * 1 * 6458902994877970217890761 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G007082P07LogY ^ 2)) = N3.frac (6341655691812936951529472) (6458902994877970217890761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (184515117026569221714942244276616303540461252825297180589029621369370438696527186215761302662030253657916824437931779815464404847039884903351570935443676261481459 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6458902994877970217890761 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (181165647331289647942793377090026157276711910606725189413559175405809685159662612565099757609015064632825052238807106946758422184110341677411763281676309226323968 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6341655691812936951529472 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (889546390506735383685618170346033705437648401496554047843495035753805729631903889459003659336674385836662600598670893557308496981490125528696289459187 : Int) * 6458902994877970217890761 * (181165647331289647942793377090026157276711910606725189413559175405809685159662612565099757609015064632825052238807106946758422184110341677411763281676309226323968 : Int) = (889546390506735383685618170346033705437648401496554047843495035753805729631903889459003659336674385836662600598670893557308496981490125528696289459187 : Int) * 184515117026569221714942244276616303540461252825297180589029621369370438696527186215761302662030253657916824437931779815464404847039884903351570935443676261481459 * (6341655691812936951529472 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogP6) / ((1 : Rat) - (q11EdgeS005G007082P07LogY ^ 2))) = N3.frac (889546390506735383685618170346033705437648401496554047843495035753805729631903889459003659336674385836662600598670893557308496981490125528696289459187) (181165647331289647942793377090026157276711910606725189413559175405809685159662612565099757609015064632825052238807106946758422184110341677411763281676309226323968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (181165647331289647942793377090026157276711910606725189413559175405809685159662612565099757609015064632825052238807106946758422184110341677411763281676309226323968 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (90582823665644823971396688545013078638355955303362594706779587702904842579831306282549878804507532316412526119403553473379211092055170838705881640838154613161984 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (889546390506735383685618170346033705437648401496554047843495035753805729631903889459003659336674385836662600598670893557308496981490125528696289459187 : Int) * (90582823665644823971396688545013078638355955303362594706779587702904842579831306282549878804507532316412526119403553473379211092055170838705881640838154613161984 : Int) = (889546390506735383685618170346033705437648401496554047843495035753805729631903889459003659336674385836662600598670893557308496981490125528696289459187 : Int) * 1 * 181165647331289647942793377090026157276711910606725189413559175405809685159662612565099757609015064632825052238807106946758422184110341677411763281676309226323968 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogP6) / ((1 : Rat) - (q11EdgeS005G007082P07LogY ^ 2)))) = N3.frac (889546390506735383685618170346033705437648401496554047843495035753805729631903889459003659336674385836662600598670893557308496981490125528696289459187) (90582823665644823971396688545013078638355955303362594706779587702904842579831306282549878804507532316412526119403553473379211092055170838705881640838154613161984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G007082P07LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G007082P07LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G007082P07LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G007082P07LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((360481390761 : Int) * 1099511627776 - (1441925563043 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G007082P07LogUp - q11EdgeS005G007082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1441925563043 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1441925563043 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1441925563043 : Int) = (1 : Int) * 1099511627776 * (1441925563043 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G007082P07LogUp - q11EdgeS005G007082P07LogDown) / q11EdgeS005G007082P07LogDown) = N3.frac (1) (1441925563043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (10998511684037344230865284958611037431191557804446522956928128727423237536598153173757082912117381670254924866304255472270374459236483252315 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (90582823665644823971396688545013078638355955303362594706779587702904842579831306282549878804507532316412526119403553473379211092055170838705881640838154613161984 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1660685100536821772808939289991906441703192513894980902957625774553255447296907281846747778082638092467562978855731813678618870021011465376274496748699501241303040 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((2981842912401097335661761274312869583079452072565610623547081106627564545925984535462629390594819859086686525545038764597755381827041710728 : Int) * 90582823665644823971396688545013078638355955303362594706779587702904842579831306282549878804507532316412526119403553473379211092055170838705881640838154613161984 - (889546390506735383685618170346033705437648401496554047843495035753805729631903889459003659336674385836662600598670893557308496981490125528696289459187 : Int) * 10998511684037344230865284958611037431191557804446522956928128727423237536598153173757082912117381670254924866304255472270374459236483252315) * (1660685100536821772808939289991906441703192513894980902957625774553255447296907281846747778082638092467562978855731813678618870021011465376274496748699501241303040 : Int) = (450233835162750784757173092345562502405891463626730832263557637737352696439360919630644956976160300285744634078540066787278611177916625385054009323492276097785753 : Int) * 10998511684037344230865284958611037431191557804446522956928128727423237536598153173757082912117381670254924866304255472270374459236483252315 * 90582823665644823971396688545013078638355955303362594706779587702904842579831306282549878804507532316412526119403553473379211092055170838705881640838154613161984 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogP6) / ((1 : Rat) - (q11EdgeS005G007082P07LogY ^ 2))))) = N3.frac (450233835162750784757173092345562502405891463626730832263557637737352696439360919630644956976160300285744634078540066787278611177916625385054009323492276097785753) (1660685100536821772808939289991906441703192513894980902957625774553255447296907281846747778082638092467562978855731813678618870021011465376274496748699501241303040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G007082P07LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1660685100536821772808939289991906441703192513894980902957625774553255447296907281846747778082638092467562978855731813678618870021011465376274496748699501241303040 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1660685100536821772808939289991906441703192513894980902957625774553255447296907281846747778082638092467562978855731813678618870021011465376274496748699501241303040 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((450233835162750784757173092345562502405891463626730832263557637737352696439360919630644956976160300285744634078540066787278611177916625385054009323492276097785753 : Int) * 1 + (0 : Int) * 1660685100536821772808939289991906441703192513894980902957625774553255447296907281846747778082638092467562978855731813678618870021011465376274496748699501241303040) * (1660685100536821772808939289991906441703192513894980902957625774553255447296907281846747778082638092467562978855731813678618870021011465376274496748699501241303040 : Int) = (450233835162750784757173092345562502405891463626730832263557637737352696439360919630644956976160300285744634078540066787278611177916625385054009323492276097785753 : Int) * 1660685100536821772808939289991906441703192513894980902957625774553255447296907281846747778082638092467562978855731813678618870021011465376274496748699501241303040 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogP6) / ((1 : Rat) - (q11EdgeS005G007082P07LogY ^ 2))))) + ((q11EdgeS005G007082P07LogK : Rat) * L2.lo)) = N3.frac (450233835162750784757173092345562502405891463626730832263557637737352696439360919630644956976160300285744634078540066787278611177916625385054009323492276097785753) (1660685100536821772808939289991906441703192513894980902957625774553255447296907281846747778082638092467562978855731813678618870021011465376274496748699501241303040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (10998511684037344230865284958611037431191557804446522956928128727423237536598153173757082912117381670254924866304255472270374459236483252315 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (90582823665644823971396688545013078638355955303362594706779587702904842579831306282549878804507532316412526119403553473379211092055170838705881640838154613161984 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4982055301610465318426817869975719325109577541684942708872877323659766341890721845540243334247914277402688936567195441035856610063034396128823490246098503723909120 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((2981842912401097335661761274312869583079452072565610623547081106627564545925984535462629390594819859086686525545038764597755381827041710728 : Int) * 90582823665644823971396688545013078638355955303362594706779587702904842579831306282549878804507532316412526119403553473379211092055170838705881640838154613161984 + (889546390506735383685618170346033705437648401496554047843495035753805729631903889459003659336674385836662600598670893557308496981490125528696289459187 : Int) * 10998511684037344230865284958611037431191557804446522956928128727423237536598153173757082912117381670254924866304255472270374459236483252315) * (4982055301610465318426817869975719325109577541684942708872877323659766341890721845540243334247914277402688936567195441035856610063034396128823490246098503723909120 : Int) = (1350701505586102457227260169242105505955738098478333820955293858474842543251001389151444298768971303384268084677653086427689631825053810823125941778633420133867829 : Int) * 10998511684037344230865284958611037431191557804446522956928128727423237536598153173757082912117381670254924866304255472270374459236483252315 * 90582823665644823971396688545013078638355955303362594706779587702904842579831306282549878804507532316412526119403553473379211092055170838705881640838154613161984 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogP6) / ((1 : Rat) - (q11EdgeS005G007082P07LogY ^ 2))))) = N3.frac (1350701505586102457227260169242105505955738098478333820955293858474842543251001389151444298768971303384268084677653086427689631825053810823125941778633420133867829) (4982055301610465318426817869975719325109577541684942708872877323659766341890721845540243334247914277402688936567195441035856610063034396128823490246098503723909120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4982055301610465318426817869975719325109577541684942708872877323659766341890721845540243334247914277402688936567195441035856610063034396128823490246098503723909120 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1441925563043 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (9009141594232306181603648951131499683742454867423042873187843261590897544106187785787058470611056559498533339181185245996124068830080282330603056502890603479040 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1350701505586102457227260169242105505955738098478333820955293858474842543251001389151444298768971303384268084677653086427689631825053810823125941778633420133867829 : Int) * 1441925563043 + (1 : Int) * 4982055301610465318426817869975719325109577541684942708872877323659766341890721845540243334247914277402688936567195441035856610063034396128823490246098503723909120) * (9009141594232306181603648951131499683742454867423042873187843261590897544106187785787058470611056559498533339181185245996124068830080282330603056502890603479040 : Int) = (2442498201789435077127481192300811161483283831169298821317677446555961922465634540606565737773739391704081567061137101843215955822929523602685072427845827248173 : Int) * 4982055301610465318426817869975719325109577541684942708872877323659766341890721845540243334247914277402688936567195441035856610063034396128823490246098503723909120 * 1441925563043 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogP6) / ((1 : Rat) - (q11EdgeS005G007082P07LogY ^ 2))))) + ((q11EdgeS005G007082P07LogUp - q11EdgeS005G007082P07LogDown) / q11EdgeS005G007082P07LogDown)) = N3.frac (2442498201789435077127481192300811161483283831169298821317677446555961922465634540606565737773739391704081567061137101843215955822929523602685072427845827248173) (9009141594232306181603648951131499683742454867423042873187843261590897544106187785787058470611056559498533339181185245996124068830080282330603056502890603479040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G007082P07LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9009141594232306181603648951131499683742454867423042873187843261590897544106187785787058470611056559498533339181185245996124068830080282330603056502890603479040 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (9009141594232306181603648951131499683742454867423042873187843261590897544106187785787058470611056559498533339181185245996124068830080282330603056502890603479040 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2442498201789435077127481192300811161483283831169298821317677446555961922465634540606565737773739391704081567061137101843215955822929523602685072427845827248173 : Int) * 1 + (0 : Int) * 9009141594232306181603648951131499683742454867423042873187843261590897544106187785787058470611056559498533339181185245996124068830080282330603056502890603479040) * (9009141594232306181603648951131499683742454867423042873187843261590897544106187785787058470611056559498533339181185245996124068830080282330603056502890603479040 : Int) = (2442498201789435077127481192300811161483283831169298821317677446555961922465634540606565737773739391704081567061137101843215955822929523602685072427845827248173 : Int) * 9009141594232306181603648951131499683742454867423042873187843261590897544106187785787058470611056559498533339181185245996124068830080282330603056502890603479040 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogP6) / ((1 : Rat) - (q11EdgeS005G007082P07LogY ^ 2))))) + ((q11EdgeS005G007082P07LogUp - q11EdgeS005G007082P07LogDown) / q11EdgeS005G007082P07LogDown)) + ((q11EdgeS005G007082P07LogK : Rat) * L2.hi)) = N3.frac (2442498201789435077127481192300811161483283831169298821317677446555961922465634540606565737773739391704081567061137101843215955822929523602685072427845827248173) (9009141594232306181603648951131499683742454867423042873187843261590897544106187785787058470611056559498533339181185245996124068830080282330603056502890603479040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1660685100536821772808939289991906441703192513894980902957625774553255447296907281846747778082638092467562978855731813678618870021011465376274496748699501241303040 : Nat) := by decide +kernel
  have hInt113 : (298092237245 : Int) * 1660685100536821772808939289991906441703192513894980902957625774553255447296907281846747778082638092467562978855731813678618870021011465376274496748699501241303040 ≤ (450233835162750784757173092345562502405891463626730832263557637737352696439360919630644956976160300285744634078540066787278611177916625385054009323492276097785753 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (450233835162750784757173092345562502405891463626730832263557637737352696439360919630644956976160300285744634078540066787278611177916625385054009323492276097785753 : Int) * 1099511627776 < ((298092237245 : Int)+1) * 1660685100536821772808939289991906441703192513894980902957625774553255447296907281846747778082638092467562978855731813678618870021011465376274496748699501241303040 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogP6) / ((1 : Rat) - (q11EdgeS005G007082P07LogY ^ 2))))) + ((q11EdgeS005G007082P07LogK : Rat) * L2.lo))) = N3.frac (298092237245) 1099511627776 := root129_rdn_cert (298092237245 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9009141594232306181603648951131499683742454867423042873187843261590897544106187785787058470611056559498533339181185245996124068830080282330603056502890603479040 : Nat) := by decide +kernel
  have hInt117 : ((298092237269 : Int)-1) * 9009141594232306181603648951131499683742454867423042873187843261590897544106187785787058470611056559498533339181185245996124068830080282330603056502890603479040 < (2442498201789435077127481192300811161483283831169298821317677446555961922465634540606565737773739391704081567061137101843215955822929523602685072427845827248173 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (2442498201789435077127481192300811161483283831169298821317677446555961922465634540606565737773739391704081567061137101843215955822929523602685072427845827248173 : Int) * 1099511627776 ≤ (298092237269 : Int) * 9009141594232306181603648951131499683742454867423042873187843261590897544106187785787058470611056559498533339181185245996124068830080282330603056502890603479040 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogP6) / ((1 : Rat) - (q11EdgeS005G007082P07LogY ^ 2))))) + ((q11EdgeS005G007082P07LogUp - q11EdgeS005G007082P07LogDown) / q11EdgeS005G007082P07LogDown)) + ((q11EdgeS005G007082P07LogK : Rat) * L2.hi))) = N3.frac (298092237269) 1099511627776 := root129_rup_cert (298092237269 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G007082P07LogPositive.lo = N3.frac (298092237245) (1099511627776) := by simp only [q11EdgeS005G007082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G007082P07LogPositive.hi = N3.frac (298092237269) (1099511627776) := by simp only [q11EdgeS005G007082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (298092237245 : Int) * 1099511627776 = (298092237245 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogP6) / ((1 : Rat) - (q11EdgeS005G007082P07LogY ^ 2))))) + ((q11EdgeS005G007082P07LogK : Rat) * L2.lo))) = q11EdgeS005G007082P07LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (298092237269 : Int) * 1099511627776 = (298092237269 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G007082P07LogY * q11EdgeS005G007082P07LogP6) / ((1 : Rat) - (q11EdgeS005G007082P07LogY ^ 2))))) + ((q11EdgeS005G007082P07LogUp - q11EdgeS005G007082P07LogDown) / q11EdgeS005G007082P07LogDown)) + ((q11EdgeS005G007082P07LogK : Rat) * L2.hi))) = q11EdgeS005G007082P07LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G007082P07LogValue : QI := ⟨((298092237245 : Rat) / 1099511627776), ((298092237269 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G007082P07LogValue_exact : logI q11EdgeS005G007082P07LogArgument = q11EdgeS005G007082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G007082P07LogArgument q11EdgeS005G007082P07LogK q11EdgeS005G007082P07LogPositive q11EdgeS005G007082P07LogValue q11EdgeS005G007082P07LogK_exact q11EdgeS005G007082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P07LogArgument = N3.frac (312337510481986336460137014926125529) (238166749634899452735740824406640625) := by simp only [q11EdgeS005G007082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (238166749634899452735740824406640625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 238166749634899452735740824406640625 < (312337510481986336460137014926125529 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G007082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P07LogPositive.lo = N3.frac (298092237245) (1099511627776) := by simp only [q11EdgeS005G007082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G007082P07LogPositive.hi = N3.frac (298092237269) (1099511627776) := by simp only [q11EdgeS005G007082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G007082P07LogValue.lo = N3.frac (298092237245) (1099511627776) := by simp only [q11EdgeS005G007082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G007082P07LogValue.hi = N3.frac (298092237269) (1099511627776) := by simp only [q11EdgeS005G007082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (298092237245 : Int) * 1099511627776 = (298092237245 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G007082P07LogPositive.lo = q11EdgeS005G007082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (298092237269 : Int) * 1099511627776 = (298092237269 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G007082P07LogPositive.hi = q11EdgeS005G007082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G007082P07AtanMagnitude : Rat := ((16822677006531227 : Rat) / 558618392125000000)
def q11EdgeS005G007082P07AtanReduced : Rat := ((16822677006531227 : Rat) / 558618392125000000)
def q11EdgeS005G007082P07AtanRatio : Rat := ((16822677006531227 : Rat) / 558618392125000000)
def q11EdgeS005G007082P07AtanDown : Rat := ((16555782301 : Rat) / 549755813888)
def q11EdgeS005G007082P07AtanUp : Rat := ((33111564603 : Rat) / 1099511627776)
def q11EdgeS005G007082P07AtanIndex : Nat := 0
theorem q11EdgeS005G007082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G007082P07AtanArgument = q11EdgeS005G007082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G007082P07AtanArgument = N3.frac (16822677006531227) (558618392125000000) := by simp only [q11EdgeS005G007082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (558618392125000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 558618392125000000 ≤ (16822677006531227 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G007082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P07AtanMagnitude = N3.frac (16822677006531227) (558618392125000000) := by simp only [q11EdgeS005G007082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (558618392125000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (558618392125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16822677006531227 : Int) * 558618392125000000 = (16822677006531227 : Int) * 558618392125000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P07AtanArgument = q11EdgeS005G007082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082P07AtanMagnitude = q11EdgeS005G007082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G007082P07AtanMagnitude = N3.frac (16822677006531227) (558618392125000000) := by simp only [q11EdgeS005G007082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (558618392125000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (16822677006531227 : Int) * 1 ≤ (1 : Int) * 558618392125000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G007082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082P07AtanReduced = N3.frac (16822677006531227) (558618392125000000) := by simp only [q11EdgeS005G007082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (558618392125000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (558618392125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16822677006531227 : Int) * 558618392125000000 = (16822677006531227 : Int) * 558618392125000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G007082P07AtanMagnitude = q11EdgeS005G007082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G007082P07AtanIndex_exact : atIdx q11EdgeS005G007082P07AtanReduced = q11EdgeS005G007082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G007082P07AtanReduced = N3.frac (16822677006531227) (558618392125000000) := by simp only [q11EdgeS005G007082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (558618392125000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (16822677006531227 : Int) * 8 < (1 : Int) * 558618392125000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G007082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G007082P07AtanIndex]
theorem q11EdgeS005G007082P07AtanRatio_exact : (q11EdgeS005G007082P07AtanReduced - (q11EdgeS005G007082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082P07AtanReduced * ((q11EdgeS005G007082P07AtanIndex : Rat) / 4)) = q11EdgeS005G007082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G007082P07AtanReduced = N3.frac (16822677006531227) (558618392125000000) := by simp only [q11EdgeS005G007082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G007082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G007082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G007082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G007082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (558618392125000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (558618392125000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((16822677006531227 : Int) * 1 - (0 : Int) * 558618392125000000) * (558618392125000000 : Int) = (16822677006531227 : Int) * 558618392125000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G007082P07AtanReduced - ((q11EdgeS005G007082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (16822677006531227) (558618392125000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (558618392125000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16822677006531227 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 558618392125000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G007082P07AtanReduced * ((q11EdgeS005G007082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G007082P07AtanReduced * ((q11EdgeS005G007082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (558618392125000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (558618392125000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (16822677006531227 : Int) * 1 * (558618392125000000 : Int) = (16822677006531227 : Int) * 558618392125000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G007082P07AtanReduced - ((q11EdgeS005G007082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P07AtanReduced * ((q11EdgeS005G007082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (16822677006531227) (558618392125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G007082P07AtanRatio = N3.frac (16822677006531227) (558618392125000000) := by simp only [q11EdgeS005G007082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (558618392125000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (558618392125000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (16822677006531227 : Int) * 558618392125000000 = (16822677006531227 : Int) * 558618392125000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082P07AtanReduced - ((q11EdgeS005G007082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082P07AtanReduced * ((q11EdgeS005G007082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082P07AtanDown_exact : rdn q11EdgeS005G007082P07AtanRatio = q11EdgeS005G007082P07AtanDown := by
  have hBridge1 : q11EdgeS005G007082P07AtanRatio = N3.frac (16822677006531227) (558618392125000000) := by simp only [q11EdgeS005G007082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (558618392125000000 : Nat) := by decide +kernel
  have hInt3 : (33111564602 : Int) * 558618392125000000 ≤ (16822677006531227 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (16822677006531227 : Int) * 1099511627776 < ((33111564602 : Int)+1) * 558618392125000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G007082P07AtanRatio) = N3.frac (33111564602) 1099511627776 := root129_rdn_cert (33111564602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P07AtanDown = N3.frac (16555782301) (549755813888) := by simp only [q11EdgeS005G007082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (33111564602 : Int) * 549755813888 = (16555782301 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G007082P07AtanRatio) = q11EdgeS005G007082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G007082P07AtanUp_exact : rup q11EdgeS005G007082P07AtanRatio = q11EdgeS005G007082P07AtanUp := by
  have hBridge1 : q11EdgeS005G007082P07AtanRatio = N3.frac (16822677006531227) (558618392125000000) := by simp only [q11EdgeS005G007082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (558618392125000000 : Nat) := by decide +kernel
  have hInt3 : ((33111564603 : Int)-1) * 558618392125000000 < (16822677006531227 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (16822677006531227 : Int) * 1099511627776 ≤ (33111564603 : Int) * 558618392125000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G007082P07AtanRatio) = N3.frac (33111564603) 1099511627776 := root129_rup_cert (33111564603 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G007082P07AtanUp = N3.frac (33111564603) (1099511627776) := by simp only [q11EdgeS005G007082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (33111564603 : Int) * 1099511627776 = (33111564603 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G007082P07AtanRatio) = q11EdgeS005G007082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G007082P07AtanH0 : Rat := ((8735148894780146092220192009585293605224333308434012375003328751350309616847844633285161493084624081060264082086857681997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G007082P07AtanH1 : Rat := ((9631732287643250320359340470672384462811942457116059145538874862400720582209306069179221635214363 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G007082P07AtanH2 : Rat := ((19119256394936088387508779543575471519685171912962623262831605266363248317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G007082P07AtanH3 : Rat := ((9036667448914370078189373456543773366022185590639 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G007082P07AtanH4 : Rat := ((3322079158591847286750575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G007082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082P07AtanP1 : Rat := ((274093927598104854601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G007082P07AtanP2 : Rat := ((75127481146155146068433633351283350869201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G007082P07AtanP3 : Rat := ((20591986377902236124616077773579839200845638370702531074043801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G007082P07AtanP4 : Rat := ((5644138423365896939978271701004183888302200266334479064878257072360178962210378401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G007082P07AtanP5 : Rat := ((1547024068367733841211104955508861625203259783945717577436136334210813002205311990181248174103295873001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G007082P07AtanP6 : Rat := ((424029902987711254103677125762019317312741903692077535780481285280276462173485076414972174038749448282485876603146466527601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G007082P07AtanH6_exact : hsum (-q11EdgeS005G007082P07AtanDown ^ 2) 6 0 = q11EdgeS005G007082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G007082P07AtanDown = N3.frac (16555782301) (549755813888) := by simp only [q11EdgeS005G007082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16555782301 : Int) * (16555782301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274093927598104854601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P07AtanDown ^ 2) = (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) := pow_two q11EdgeS005G007082P07AtanDown
  have hBridge8 : (q11EdgeS005G007082P07AtanDown ^ 2) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P07AtanDown ^ 2)) = N3.frac (-274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G007082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G007082P07AtanH5_exact : hsum (-q11EdgeS005G007082P07AtanDown ^ 2) 5 1 = q11EdgeS005G007082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G007082P07AtanDown = N3.frac (16555782301) (549755813888) := by simp only [q11EdgeS005G007082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16555782301 : Int) * (16555782301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274093927598104854601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P07AtanDown ^ 2) = (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) := pow_two q11EdgeS005G007082P07AtanDown
  have hBridge8 : (q11EdgeS005G007082P07AtanDown ^ 2) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P07AtanDown ^ 2)) = N3.frac (-274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-274093927598104854601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH6)) = q11EdgeS005G007082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P07AtanDown ^ 2) 5 0 q11EdgeS005G007082P07AtanH6 q11EdgeS005G007082P07AtanH5 q11EdgeS005G007082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8b4313d327966ec7 : q11EdgeS005G007082P07AtanH4 = N3.frac (3322079158591847286750575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P07AtanH4_exact : hsum (-q11EdgeS005G007082P07AtanDown ^ 2) 4 2 = q11EdgeS005G007082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G007082P07AtanDown = N3.frac (16555782301) (549755813888) := by simp only [q11EdgeS005G007082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16555782301 : Int) * (16555782301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274093927598104854601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P07AtanDown ^ 2) = (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) := pow_two q11EdgeS005G007082P07AtanDown
  have hBridge8 : (q11EdgeS005G007082P07AtanDown ^ 2) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P07AtanDown ^ 2)) = N3.frac (-274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P07AtanH4 = N3.frac (3322079158591847286750575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8b4313d327966ec7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-274093927598104854601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-274093927598104854601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH5) = N3.frac (-274093927598104854601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-274093927598104854601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322079158591847286750575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH5)) = N3.frac (3322079158591847286750575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322079158591847286750575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322079158591847286750575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH5)) = q11EdgeS005G007082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P07AtanDown ^ 2) 4 1 q11EdgeS005G007082P07AtanH5 q11EdgeS005G007082P07AtanH4 q11EdgeS005G007082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4e4cf86c188c4e5b : q11EdgeS005G007082P07AtanH3 = N3.frac (9036667448914370078189373456543773366022185590639) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P07AtanH3_exact : hsum (-q11EdgeS005G007082P07AtanDown ^ 2) 3 3 = q11EdgeS005G007082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G007082P07AtanDown = N3.frac (16555782301) (549755813888) := by simp only [q11EdgeS005G007082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16555782301 : Int) * (16555782301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274093927598104854601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P07AtanDown ^ 2) = (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) := pow_two q11EdgeS005G007082P07AtanDown
  have hBridge8 : (q11EdgeS005G007082P07AtanDown ^ 2) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P07AtanDown ^ 2)) = N3.frac (-274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P07AtanH3 = N3.frac (9036667448914370078189373456543773366022185590639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4e4cf86c188c4e5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P07AtanH4 = N3.frac (3322079158591847286750575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8b4313d327966ec7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-274093927598104854601 : Int) * (3322079158591847286750575 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-910561724370246885132349412603974014128145575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH4) = N3.frac (-910561724370246885132349412603974014128145575) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-910561724370246885132349412603974014128145575 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036667448914370078189373456543773366022185590639 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH4)) = N3.frac (9036667448914370078189373456543773366022185590639) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036667448914370078189373456543773366022185590639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036667448914370078189373456543773366022185590639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH4)) = q11EdgeS005G007082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P07AtanDown ^ 2) 3 2 q11EdgeS005G007082P07AtanH4 q11EdgeS005G007082P07AtanH3 q11EdgeS005G007082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d76483372e83f042 : q11EdgeS005G007082P07AtanH2 = N3.frac (19119256394936088387508779543575471519685171912962623262831605266363248317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P07AtanH2_exact : hsum (-q11EdgeS005G007082P07AtanDown ^ 2) 2 4 = q11EdgeS005G007082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G007082P07AtanDown = N3.frac (16555782301) (549755813888) := by simp only [q11EdgeS005G007082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16555782301 : Int) * (16555782301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274093927598104854601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P07AtanDown ^ 2) = (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) := pow_two q11EdgeS005G007082P07AtanDown
  have hBridge8 : (q11EdgeS005G007082P07AtanDown ^ 2) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P07AtanDown ^ 2)) = N3.frac (-274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P07AtanH2 = N3.frac (19119256394936088387508779543575471519685171912962623262831605266363248317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d76483372e83f042
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P07AtanH3 = N3.frac (9036667448914370078189373456543773366022185590639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4e4cf86c188c4e5b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-274093927598104854601 : Int) * (9036667448914370078189373456543773366022185590639 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2476895673470886252072741331288606901860431578737653615782376401680039 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH3) = N3.frac (-2476895673470886252072741331288606901860431578737653615782376401680039) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2476895673470886252072741331288606901860431578737653615782376401680039 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19119256394936088387508779543575471519685171912962623262831605266363248317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH3)) = N3.frac (19119256394936088387508779543575471519685171912962623262831605266363248317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19119256394936088387508779543575471519685171912962623262831605266363248317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19119256394936088387508779543575471519685171912962623262831605266363248317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH3)) = q11EdgeS005G007082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P07AtanDown ^ 2) 2 3 q11EdgeS005G007082P07AtanH3 q11EdgeS005G007082P07AtanH2 q11EdgeS005G007082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c43a58f7bd6c81cd : q11EdgeS005G007082P07AtanH1 = N3.frac (9631732287643250320359340470672384462811942457116059145538874862400720582209306069179221635214363) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P07AtanH1_exact : hsum (-q11EdgeS005G007082P07AtanDown ^ 2) 1 5 = q11EdgeS005G007082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G007082P07AtanDown = N3.frac (16555782301) (549755813888) := by simp only [q11EdgeS005G007082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16555782301 : Int) * (16555782301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274093927598104854601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P07AtanDown ^ 2) = (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) := pow_two q11EdgeS005G007082P07AtanDown
  have hBridge8 : (q11EdgeS005G007082P07AtanDown ^ 2) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P07AtanDown ^ 2)) = N3.frac (-274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P07AtanH1 = N3.frac (9631732287643250320359340470672384462811942457116059145538874862400720582209306069179221635214363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c43a58f7bd6c81cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P07AtanH2 = N3.frac (19119256394936088387508779543575471519685171912962623262831605266363248317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d76483372e83f042
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-274093927598104854601 : Int) * (19119256394936088387508779543575471519685171912962623262831605266363248317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5240472078043215446323867709774491743228337110245343870629266640934821215068287369689342956517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH2) = N3.frac (-5240472078043215446323867709774491743228337110245343870629266640934821215068287369689342956517) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5240472078043215446323867709774491743228337110245343870629266640934821215068287369689342956517 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631732287643250320359340470672384462811942457116059145538874862400720582209306069179221635214363 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH2)) = N3.frac (9631732287643250320359340470672384462811942457116059145538874862400720582209306069179221635214363) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9631732287643250320359340470672384462811942457116059145538874862400720582209306069179221635214363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631732287643250320359340470672384462811942457116059145538874862400720582209306069179221635214363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH2)) = q11EdgeS005G007082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P07AtanDown ^ 2) 1 4 q11EdgeS005G007082P07AtanH2 q11EdgeS005G007082P07AtanH1 q11EdgeS005G007082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7e5b0b5e58927045 : q11EdgeS005G007082P07AtanH0 = N3.frac (8735148894780146092220192009585293605224333308434012375003328751350309616847844633285161493084624081060264082086857681997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P07AtanH0_exact : hsum (-q11EdgeS005G007082P07AtanDown ^ 2) 0 6 = q11EdgeS005G007082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G007082P07AtanDown = N3.frac (16555782301) (549755813888) := by simp only [q11EdgeS005G007082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16555782301 : Int) * (16555782301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274093927598104854601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082P07AtanDown ^ 2) = (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) := pow_two q11EdgeS005G007082P07AtanDown
  have hBridge8 : (q11EdgeS005G007082P07AtanDown ^ 2) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082P07AtanDown ^ 2)) = N3.frac (-274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082P07AtanH0 = N3.frac (8735148894780146092220192009585293605224333308434012375003328751350309616847844633285161493084624081060264082086857681997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7e5b0b5e58927045
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G007082P07AtanH1 = N3.frac (9631732287643250320359340470672384462811942457116059145538874862400720582209306069179221635214363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c43a58f7bd6c81cd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-274093927598104854601 : Int) * (9631732287643250320359340470672384462811942457116059145538874862400720582209306069179221635214363 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2639999332293617894807923022554192190149672184405078080884793975221643199376791902066191598654811445013741043581834163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH1) = N3.frac (-2639999332293617894807923022554192190149672184405078080884793975221643199376791902066191598654811445013741043581834163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2639999332293617894807923022554192190149672184405078080884793975221643199376791902066191598654811445013741043581834163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735148894780146092220192009585293605224333308434012375003328751350309616847844633285161493084624081060264082086857681997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH1)) = N3.frac (8735148894780146092220192009585293605224333308434012375003328751350309616847844633285161493084624081060264082086857681997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735148894780146092220192009585293605224333308434012375003328751350309616847844633285161493084624081060264082086857681997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735148894780146092220192009585293605224333308434012375003328751350309616847844633285161493084624081060264082086857681997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G007082P07AtanDown ^ 2)) * q11EdgeS005G007082P07AtanH1)) = q11EdgeS005G007082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G007082P07AtanDown ^ 2) 0 5 q11EdgeS005G007082P07AtanH1 q11EdgeS005G007082P07AtanH0 q11EdgeS005G007082P07AtanH1_exact hBridge33
theorem q11EdgeS005G007082P07AtanP0_exact : (q11EdgeS005G007082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G007082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e201b91a0451d909 : q11EdgeS005G007082P07AtanP1 = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P07AtanP1_exact : (q11EdgeS005G007082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G007082P07AtanP1 = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e201b91a0451d909
  have hBridge2 : q11EdgeS005G007082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G007082P07AtanDown = N3.frac (16555782301) (549755813888) := by simp only [q11EdgeS005G007082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16555782301 : Int) * (16555782301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274093927598104854601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P07AtanDown ^ 2) = (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) := pow_two q11EdgeS005G007082P07AtanDown
  have hBridge10 : (q11EdgeS005G007082P07AtanDown ^ 2) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (274093927598104854601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274093927598104854601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P07AtanP0 * (q11EdgeS005G007082P07AtanDown ^ 2)) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (274093927598104854601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (274093927598104854601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P07AtanP0 * (q11EdgeS005G007082P07AtanDown ^ 2)) = q11EdgeS005G007082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P07AtanDown ^ 2) 0 q11EdgeS005G007082P07AtanP0 q11EdgeS005G007082P07AtanP1 q11EdgeS005G007082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4201f2fe3716c6d5 : q11EdgeS005G007082P07AtanP2 = N3.frac (75127481146155146068433633351283350869201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P07AtanP2_exact : (q11EdgeS005G007082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G007082P07AtanP2 = N3.frac (75127481146155146068433633351283350869201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4201f2fe3716c6d5
  have hBridge2 : q11EdgeS005G007082P07AtanP1 = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e201b91a0451d909
  have hBridge3 : q11EdgeS005G007082P07AtanDown = N3.frac (16555782301) (549755813888) := by simp only [q11EdgeS005G007082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16555782301 : Int) * (16555782301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274093927598104854601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P07AtanDown ^ 2) = (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) := pow_two q11EdgeS005G007082P07AtanDown
  have hBridge10 : (q11EdgeS005G007082P07AtanDown ^ 2) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (274093927598104854601 : Int) * (274093927598104854601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (75127481146155146068433633351283350869201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P07AtanP1 * (q11EdgeS005G007082P07AtanDown ^ 2)) = N3.frac (75127481146155146068433633351283350869201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75127481146155146068433633351283350869201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (75127481146155146068433633351283350869201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P07AtanP1 * (q11EdgeS005G007082P07AtanDown ^ 2)) = q11EdgeS005G007082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P07AtanDown ^ 2) 1 q11EdgeS005G007082P07AtanP1 q11EdgeS005G007082P07AtanP2 q11EdgeS005G007082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_afcfbc14fa129568 : q11EdgeS005G007082P07AtanP3 = N3.frac (20591986377902236124616077773579839200845638370702531074043801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P07AtanP3_exact : (q11EdgeS005G007082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G007082P07AtanP3 = N3.frac (20591986377902236124616077773579839200845638370702531074043801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_afcfbc14fa129568
  have hBridge2 : q11EdgeS005G007082P07AtanP2 = N3.frac (75127481146155146068433633351283350869201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4201f2fe3716c6d5
  have hBridge3 : q11EdgeS005G007082P07AtanDown = N3.frac (16555782301) (549755813888) := by simp only [q11EdgeS005G007082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16555782301 : Int) * (16555782301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274093927598104854601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P07AtanDown ^ 2) = (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) := pow_two q11EdgeS005G007082P07AtanDown
  have hBridge10 : (q11EdgeS005G007082P07AtanDown ^ 2) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75127481146155146068433633351283350869201 : Int) * (274093927598104854601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (20591986377902236124616077773579839200845638370702531074043801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P07AtanP2 * (q11EdgeS005G007082P07AtanDown ^ 2)) = N3.frac (20591986377902236124616077773579839200845638370702531074043801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20591986377902236124616077773579839200845638370702531074043801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (20591986377902236124616077773579839200845638370702531074043801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P07AtanP2 * (q11EdgeS005G007082P07AtanDown ^ 2)) = q11EdgeS005G007082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P07AtanDown ^ 2) 2 q11EdgeS005G007082P07AtanP2 q11EdgeS005G007082P07AtanP3 q11EdgeS005G007082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2891016ae810fbdb : q11EdgeS005G007082P07AtanP4 = N3.frac (5644138423365896939978271701004183888302200266334479064878257072360178962210378401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P07AtanP4_exact : (q11EdgeS005G007082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G007082P07AtanP4 = N3.frac (5644138423365896939978271701004183888302200266334479064878257072360178962210378401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2891016ae810fbdb
  have hBridge2 : q11EdgeS005G007082P07AtanP3 = N3.frac (20591986377902236124616077773579839200845638370702531074043801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_afcfbc14fa129568
  have hBridge3 : q11EdgeS005G007082P07AtanDown = N3.frac (16555782301) (549755813888) := by simp only [q11EdgeS005G007082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16555782301 : Int) * (16555782301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274093927598104854601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P07AtanDown ^ 2) = (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) := pow_two q11EdgeS005G007082P07AtanDown
  have hBridge10 : (q11EdgeS005G007082P07AtanDown ^ 2) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20591986377902236124616077773579839200845638370702531074043801 : Int) * (274093927598104854601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5644138423365896939978271701004183888302200266334479064878257072360178962210378401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P07AtanP3 * (q11EdgeS005G007082P07AtanDown ^ 2)) = N3.frac (5644138423365896939978271701004183888302200266334479064878257072360178962210378401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5644138423365896939978271701004183888302200266334479064878257072360178962210378401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5644138423365896939978271701004183888302200266334479064878257072360178962210378401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P07AtanP3 * (q11EdgeS005G007082P07AtanDown ^ 2)) = q11EdgeS005G007082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P07AtanDown ^ 2) 3 q11EdgeS005G007082P07AtanP3 q11EdgeS005G007082P07AtanP4 q11EdgeS005G007082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_543deef99f9818e9 : q11EdgeS005G007082P07AtanP5 = N3.frac (1547024068367733841211104955508861625203259783945717577436136334210813002205311990181248174103295873001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P07AtanP5_exact : (q11EdgeS005G007082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G007082P07AtanP5 = N3.frac (1547024068367733841211104955508861625203259783945717577436136334210813002205311990181248174103295873001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_543deef99f9818e9
  have hBridge2 : q11EdgeS005G007082P07AtanP4 = N3.frac (5644138423365896939978271701004183888302200266334479064878257072360178962210378401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2891016ae810fbdb
  have hBridge3 : q11EdgeS005G007082P07AtanDown = N3.frac (16555782301) (549755813888) := by simp only [q11EdgeS005G007082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16555782301 : Int) * (16555782301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274093927598104854601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P07AtanDown ^ 2) = (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) := pow_two q11EdgeS005G007082P07AtanDown
  have hBridge10 : (q11EdgeS005G007082P07AtanDown ^ 2) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5644138423365896939978271701004183888302200266334479064878257072360178962210378401 : Int) * (274093927598104854601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1547024068367733841211104955508861625203259783945717577436136334210813002205311990181248174103295873001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P07AtanP4 * (q11EdgeS005G007082P07AtanDown ^ 2)) = N3.frac (1547024068367733841211104955508861625203259783945717577436136334210813002205311990181248174103295873001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1547024068367733841211104955508861625203259783945717577436136334210813002205311990181248174103295873001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1547024068367733841211104955508861625203259783945717577436136334210813002205311990181248174103295873001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P07AtanP4 * (q11EdgeS005G007082P07AtanDown ^ 2)) = q11EdgeS005G007082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P07AtanDown ^ 2) 4 q11EdgeS005G007082P07AtanP4 q11EdgeS005G007082P07AtanP5 q11EdgeS005G007082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e716a348f3de7c8c : q11EdgeS005G007082P07AtanP6 = N3.frac (424029902987711254103677125762019317312741903692077535780481285280276462173485076414972174038749448282485876603146466527601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P07AtanP6_exact : (q11EdgeS005G007082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G007082P07AtanP6 = N3.frac (424029902987711254103677125762019317312741903692077535780481285280276462173485076414972174038749448282485876603146466527601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e716a348f3de7c8c
  have hBridge2 : q11EdgeS005G007082P07AtanP5 = N3.frac (1547024068367733841211104955508861625203259783945717577436136334210813002205311990181248174103295873001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_543deef99f9818e9
  have hBridge3 : q11EdgeS005G007082P07AtanDown = N3.frac (16555782301) (549755813888) := by simp only [q11EdgeS005G007082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16555782301 : Int) * (16555782301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (274093927598104854601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G007082P07AtanDown ^ 2) = (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanDown) := pow_two q11EdgeS005G007082P07AtanDown
  have hBridge10 : (q11EdgeS005G007082P07AtanDown ^ 2) = N3.frac (274093927598104854601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1547024068367733841211104955508861625203259783945717577436136334210813002205311990181248174103295873001 : Int) * (274093927598104854601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (424029902987711254103677125762019317312741903692077535780481285280276462173485076414972174038749448282485876603146466527601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G007082P07AtanP5 * (q11EdgeS005G007082P07AtanDown ^ 2)) = N3.frac (424029902987711254103677125762019317312741903692077535780481285280276462173485076414972174038749448282485876603146466527601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (424029902987711254103677125762019317312741903692077535780481285280276462173485076414972174038749448282485876603146466527601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (424029902987711254103677125762019317312741903692077535780481285280276462173485076414972174038749448282485876603146466527601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082P07AtanP5 * (q11EdgeS005G007082P07AtanDown ^ 2)) = q11EdgeS005G007082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082P07AtanDown ^ 2) 5 q11EdgeS005G007082P07AtanP5 q11EdgeS005G007082P07AtanP6 q11EdgeS005G007082P07AtanP5_exact hBridge19
def q11EdgeS005G007082P07AtanSeries : QI := ⟨((568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019 : Rat) / (45045 * 2 ^ 507)), ((568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G007082P07AtanShifted : QI := ⟨((568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019 : Rat) / (45045 * 2 ^ 507)), ((568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G007082P07AtanPositive : QI := ⟨((568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019 : Rat) / (45045 * 2 ^ 507)), ((568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G007082P07AtanValue : QI := ⟨((33101560411 : Rat) / 1099511627776), ((33101560413 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_740df62790b2a5d0 : q11EdgeS005G007082P07AtanSeries.lo = N3.frac (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_447242d881df66a8 : q11EdgeS005G007082P07AtanSeries.hi = N3.frac (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P07AtanSeries_exact : atser q11EdgeS005G007082P07AtanRatio = q11EdgeS005G007082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G007082P07AtanRatio q11EdgeS005G007082P07AtanDown q11EdgeS005G007082P07AtanUp q11EdgeS005G007082P07AtanH0 q11EdgeS005G007082P07AtanP6 q11EdgeS005G007082P07AtanSeries
    q11EdgeS005G007082P07AtanDown_exact q11EdgeS005G007082P07AtanUp_exact q11EdgeS005G007082P07AtanH0_exact q11EdgeS005G007082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P07AtanDown = N3.frac (16555782301) (549755813888) := by simp only [q11EdgeS005G007082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082P07AtanUp = N3.frac (33111564603) (1099511627776) := by simp only [q11EdgeS005G007082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G007082P07AtanH0 = N3.frac (8735148894780146092220192009585293605224333308434012375003328751350309616847844633285161493084624081060264082086857681997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7e5b0b5e58927045
  have hBridge7 : q11EdgeS005G007082P07AtanP6 = N3.frac (424029902987711254103677125762019317312741903692077535780481285280276462173485076414972174038749448282485876603146466527601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e716a348f3de7c8c
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (16555782301 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G007082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16555782301 : Int) * (8735148894780146092220192009585293605224333308434012375003328751350309616847844633285161493084624081060264082086857681997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (144617223468800853959773368667113826219261498522296596104495084957689885805479637589740312133137153256455909404599609556311818935097 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanH0) = N3.frac (144617223468800853959773368667113826219261498522296596104495084957689885805479637589740312133137153256455909404599609556311818935097) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16555782301 : Int) * (424029902987711254103677125762019317312741903692077535780481285280276462173485076414972174038749448282485876603146466527601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7020146762978697001188171377709390551586395290926343820794186284104932876838680219598628850358219804048694524148842271448345563789901 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanP6) = N3.frac (7020146762978697001188171377709390551586395290926343820794186284104932876838680219598628850358219804048694524148842271448345563789901) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (7020146762978697001188171377709390551586395290926343820794186284104932876838680219598628850358219804048694524148842271448345563789901 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7020146762978697001188171377709390551586395290926343820794186284104932876838680219598628850358219804048694524148842271448345563789901 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanP6) / (13 : Rat)) = N3.frac (7020146762978697001188171377709390551586395290926343820794186284104932876838680219598628850358219804048694524148842271448345563789901) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((144617223468800853959773368667113826219261498522296596104495084957689885805479637589740312133137153256455909404599609556311818935097 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7020146762978697001188171377709390551586395290926343820794186284104932876838680219598628850358219804048694524148842271448345563789901 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanH0) - ((q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanP6) / (13 : Rat))) = N3.frac (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((144617223468800853959773368667113826219261498522296596104495084957689885805479637589740312133137153256455909404599609556311818935097 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7020146762978697001188171377709390551586395290926343820794186284104932876838680219598628850358219804048694524148842271448345563789901 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (568202360090339188622299662167435279111364604707749856413165785354292660978822390419211702311126993885810394123999530342444745415592410640059689625146448949 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanH0) + ((q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanP6) / (13 : Rat))) = N3.frac (568202360090339188622299662167435279111364604707749856413165785354292660978822390419211702311126993885810394123999530342444745415592410640059689625146448949) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((33111564603 : Int) * 549755813888 - (16555782301 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G007082P07AtanUp - q11EdgeS005G007082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((568202360090339188622299662167435279111364604707749856413165785354292660978822390419211702311126993885810394123999530342444745415592410640059689625146448949 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanH0) + ((q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P07AtanUp - q11EdgeS005G007082P07AtanDown)) = N3.frac (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G007082P07AtanSeries.lo = N3.frac (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_740df62790b2a5d0
  have hBridge52 : q11EdgeS005G007082P07AtanSeries.hi = N3.frac (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_447242d881df66a8
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanH0) - ((q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanP6) / (13 : Rat))) = q11EdgeS005G007082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanH0) + ((q11EdgeS005G007082P07AtanDown * q11EdgeS005G007082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G007082P07AtanUp - q11EdgeS005G007082P07AtanDown)) = q11EdgeS005G007082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6e1e972759bc1f27 : q11EdgeS005G007082P07AtanShifted.lo = N3.frac (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_736802d4aa2c9d86 : q11EdgeS005G007082P07AtanShifted.hi = N3.frac (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P07AtanShifted_exact : atanS q11EdgeS005G007082P07AtanReduced = q11EdgeS005G007082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G007082P07AtanReduced q11EdgeS005G007082P07AtanRatio q11EdgeS005G007082P07AtanIndex q11EdgeS005G007082P07AtanSeries q11EdgeS005G007082P07AtanShifted
    q11EdgeS005G007082P07AtanIndex_exact q11EdgeS005G007082P07AtanRatio_exact q11EdgeS005G007082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P07AtanSeries.lo = N3.frac (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_740df62790b2a5d0
  have hBridge5 : q11EdgeS005G007082P07AtanSeries.hi = N3.frac (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_447242d881df66a8
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G007082P07AtanSeries.lo) = N3.frac (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G007082P07AtanSeries.hi) = N3.frac (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G007082P07AtanShifted.lo = N3.frac (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e1e972759bc1f27
  have hBridge17 : q11EdgeS005G007082P07AtanShifted.hi = N3.frac (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_736802d4aa2c9d86
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G007082P07AtanSeries.lo) = q11EdgeS005G007082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G007082P07AtanSeries.hi) = q11EdgeS005G007082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G007082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7c73d828fdfbef3b : q11EdgeS005G007082P07AtanPositive.lo = N3.frac (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a94b73e6f850ecf0 : q11EdgeS005G007082P07AtanPositive.hi = N3.frac (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G007082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082P07AtanPositive_exact : atanP q11EdgeS005G007082P07AtanMagnitude = q11EdgeS005G007082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082P07AtanMagnitude q11EdgeS005G007082P07AtanReduced q11EdgeS005G007082P07AtanShifted q11EdgeS005G007082P07AtanPositive
    q11EdgeS005G007082P07AtanReduced_exact q11EdgeS005G007082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P07AtanMagnitude = N3.frac (16822677006531227) (558618392125000000) := by simp only [q11EdgeS005G007082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (558618392125000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (16822677006531227 : Int) * 1 ≤ (1 : Int) * 558618392125000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G007082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P07AtanShifted.lo = N3.frac (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6e1e972759bc1f27
  have hBridge10 : q11EdgeS005G007082P07AtanShifted.hi = N3.frac (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_736802d4aa2c9d86
  have hBridge11 : q11EdgeS005G007082P07AtanPositive.lo = N3.frac (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c73d828fdfbef3b
  have hBridge12 : q11EdgeS005G007082P07AtanPositive.hi = N3.frac (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a94b73e6f850ecf0
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G007082P07AtanShifted.lo = q11EdgeS005G007082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G007082P07AtanShifted.hi = q11EdgeS005G007082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G007082P07AtanValue_exact : atanI q11EdgeS005G007082P07AtanArgument = q11EdgeS005G007082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G007082P07AtanArgument q11EdgeS005G007082P07AtanMagnitude q11EdgeS005G007082P07AtanPositive q11EdgeS005G007082P07AtanValue
    q11EdgeS005G007082P07AtanMagnitude_exact q11EdgeS005G007082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P07AtanArgument = N3.frac (16822677006531227) (558618392125000000) := by simp only [q11EdgeS005G007082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (558618392125000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 558618392125000000 ≤ (16822677006531227 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G007082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082P07AtanPositive.lo = N3.frac (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c73d828fdfbef3b
  have hBridge10 : q11EdgeS005G007082P07AtanPositive.hi = N3.frac (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a94b73e6f850ecf0
  have hInt11 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (33101560411 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) ≤ (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1239627064494045696791569902678131034478908624020529783280968090959310868998152621838499759967546066592763548177924839967970907283842640059742447696697360384 rfl
  have hInt13 : (568202360090339188573650045099992908893130577060223779890672065988173098300718679470364517474634939963991896191017067100387292363240933698922654868082435019 : Int) * 1099511627776 < ((33101560411 : Int)+1) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17633957566889213251655678723702567053405717419372731457330213947554653528960063739725263607561459086541532859697395915054133581818161523791417043537023205375 rfl
  have hBridge14 : (rdn q11EdgeS005G007082P07AtanPositive.lo) = N3.frac (33101560411) 1099511627776 := root129_rdn_cert (33101560411 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt16 : ((33101560413 : Int)-1) * ((45045 * 2 ^ 507 : Nat) : Int) < (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1239627117984865349294201954400251129322893000674336642259623355798380007311314292085022373235767370913603065914601348871643063311153062077085118503336280063 rfl
  have hInt17 : (568202360107504613848005700993434308312540529542032766976684294325294946775492906773598462852914004190070037170983710531942274874616513919414369900002630709 : Int) * 1099511627776 ≤ (33101560413 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17633957513398393599153046671980446958561733042718924598351558682715584390646902069478740994293237782220693341960719406150461425790851101774074372730384285696 rfl
  have hBridge18 : (rup q11EdgeS005G007082P07AtanPositive.hi) = N3.frac (33101560413) 1099511627776 := root129_rup_cert (33101560413 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G007082P07AtanValue.lo = N3.frac (33101560411) (1099511627776) := by simp only [q11EdgeS005G007082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G007082P07AtanValue.hi = N3.frac (33101560413) (1099511627776) := by simp only [q11EdgeS005G007082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (33101560411 : Int) * 1099511627776 = (33101560411 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G007082P07AtanPositive.lo) = q11EdgeS005G007082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (33101560413 : Int) * 1099511627776 = (33101560413 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G007082P07AtanPositive.hi) = q11EdgeS005G007082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G007082P07 : EV := ⟨⟨((5126325205 : Rat) / 1099511627776), ((5126325209 : Rat) / 1099511627776)⟩, ⟨((298092237245 : Rat) / 2199023255552), ((298092237269 : Rat) / 2199023255552)⟩, ⟨((33101560411 : Rat) / 1099511627776), ((33101560413 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G007082P07AtU_exact : edge q11EdgeS005G007082P07U q11EdgeS005G007082Y = q11EdgeS005G007082P07 := by
  refine q11Edge082_exact q11EdgeS005G007082P07U q11EdgeS005G007082Y q11EdgeS005G007082P07LogArgument q11EdgeS005G007082P07AtanArgument q11EdgeS005G007082P07LogValue q11EdgeS005G007082P07AtanValue q11EdgeS005G007082P07
    q11EdgeS005G007082P07LogArgument_exact q11EdgeS005G007082P07AtanArgument_exact q11EdgeS005G007082P07LogValue_exact q11EdgeS005G007082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G007082P07U = N3.frac (16822677006531227) (488023308495505625) := by simp only [q11EdgeS005G007082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G007082Y = N3.frac (893789427400000) (780837293592809) := by simp only [q11EdgeS005G007082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (488023308495505625 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 488023308495505625 ≤ (16822677006531227 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G007082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 780837293592809 ≤ (893789427400000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G007082P07LogValue.lo = N3.frac (298092237245) (1099511627776) := by simp only [q11EdgeS005G007082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G007082P07LogValue.hi = N3.frac (298092237269) (1099511627776) := by simp only [q11EdgeS005G007082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (298092237245 : Int) * (2199023255552 : Int) = (298092237245 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P07LogValue.lo) = N3.frac (298092237245) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (298092237269 : Int) * (2199023255552 : Int) = (298092237269 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P07LogValue.hi) = N3.frac (298092237269) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G007082P07AtanValue.lo = N3.frac (33101560411) (1099511627776) := by simp only [q11EdgeS005G007082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G007082P07AtanValue.hi = N3.frac (33101560413) (1099511627776) := by simp only [q11EdgeS005G007082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((298092237245 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1900931018307 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1900931018307) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (488023308495505625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1073174604633044798647828480000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (16822677006531227 : Int) * (-1900931018307 : Int) * (1073174604633044798647828480000 : Int) = (-31978748532675159830904172689 : Int) * 488023308495505625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P07LogValue.lo) - (1 : Rat))) = N3.frac (-31978748532675159830904172689) (1073174604633044798647828480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (893789427400000 : Int) * (33101560411 : Int) * (13414682557913059983097856 : Int) = (462278511340534354084375 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G007082Y * q11EdgeS005G007082P07AtanValue.lo) = N3.frac (462278511340534354084375) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1073174604633044798647828480000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1073174604633044798647828480000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-31978748532675159830904172689 : Int) * 13414682557913059983097856 + (462278511340534354084375 : Int) * 1073174604633044798647828480000) * (1073174604633044798647828480000 : Int) = (5003532374567588495845827311 : Int) * 1073174604633044798647828480000 * 13414682557913059983097856 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P07AtanValue.lo)) = N3.frac (5003532374567588495845827311) (1073174604633044798647828480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((298092237269 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1900931018283 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1900931018283) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (488023308495505625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1073174604633044798647828480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (16822677006531227 : Int) * (-1900931018283 : Int) * (1073174604633044798647828480000 : Int) = (-31978748532271415582747423241 : Int) * 488023308495505625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P07LogValue.hi) - (1 : Rat))) = N3.frac (-31978748532271415582747423241) (1073174604633044798647828480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (893789427400000 : Int) * (33101560413 : Int) * (13414682557913059983097856 : Int) = (462278511368465273690625 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G007082Y * q11EdgeS005G007082P07AtanValue.hi) = N3.frac (462278511368465273690625) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1073174604633044798647828480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1073174604633044798647828480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-31978748532271415582747423241 : Int) * 13414682557913059983097856 + (462278511368465273690625 : Int) * 1073174604633044798647828480000) * (1073174604633044798647828480000 : Int) = (5003532377205806312502576759 : Int) * 1073174604633044798647828480000 * 13414682557913059983097856 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P07AtanValue.hi)) = N3.frac (5003532377205806312502576759) (1073174604633044798647828480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1073174604633044798647828480000 : Nat) := by decide +kernel
  have hInt79 : (5126325205 : Int) * 1073174604633044798647828480000 ≤ (5003532374567588495845827311 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5003532374567588495845827311 : Int) * 1099511627776 < ((5126325205 : Int)+1) * 1073174604633044798647828480000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P07AtanValue.lo))) = N3.frac (5126325205) 1099511627776 := root129_rdn_cert (5126325205 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1073174604633044798647828480000 : Nat) := by decide +kernel
  have hInt83 : ((5126325209 : Int)-1) * 1073174604633044798647828480000 < (5003532377205806312502576759 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5003532377205806312502576759 : Int) * 1099511627776 ≤ (5126325209 : Int) * 1073174604633044798647828480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P07AtanValue.hi))) = N3.frac (5126325209) 1099511627776 := root129_rup_cert (5126325209 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G007082P07.g.lo = N3.frac (5126325205) (1099511627776) := by simp only [q11EdgeS005G007082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5126325205 : Int) * 1099511627776 = (5126325205 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P07AtanValue.lo))) = q11EdgeS005G007082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G007082P07.g.hi = N3.frac (5126325209) (1099511627776) := by simp only [q11EdgeS005G007082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5126325209 : Int) * 1099511627776 = (5126325209 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G007082Y * q11EdgeS005G007082P07AtanValue.hi))) = q11EdgeS005G007082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G007082P07.l.lo = N3.frac (298092237245) (2199023255552) := by simp only [q11EdgeS005G007082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (298092237245 : Int) * 2199023255552 = (298092237245 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P07LogValue.lo) = q11EdgeS005G007082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G007082P07.l.hi = N3.frac (298092237269) (2199023255552) := by simp only [q11EdgeS005G007082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (298092237269 : Int) * 2199023255552 = (298092237269 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G007082P07LogValue.hi) = q11EdgeS005G007082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G007082P07.a.lo = N3.frac (33101560411) (1099511627776) := by simp only [q11EdgeS005G007082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (33101560411 : Int) * 1099511627776 = (33101560411 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G007082P07AtanValue.lo = q11EdgeS005G007082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G007082P07.a.hi = N3.frac (33101560413) (1099511627776) := by simp only [q11EdgeS005G007082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (33101560413 : Int) * 1099511627776 = (33101560413 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G007082P07AtanValue.hi = q11EdgeS005G007082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G007082P07_exact : edge (q11EdgeS005G007082X - pinnedEdge 7) q11EdgeS005G007082Y = q11EdgeS005G007082P07 := by
  rw [q11EdgeS005G007082P07U_exact]
  exact q11EdgeS005G007082P07AtU_exact

end Li2Lean.P0.Q11Data
end
