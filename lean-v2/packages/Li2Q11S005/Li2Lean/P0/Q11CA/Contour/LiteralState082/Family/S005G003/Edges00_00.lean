/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G003.Coordinates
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

def q11EdgeS005G003082P00U : Rat := ((9500253771692241786399 : Rat) / 8202764188675058005000)
def q11EdgeS005G003082P00LogArgument : Rat := ((174232900135707024144943451212094878741387201 : Rat) / 67285340335009982600929153190114580025000000)
def q11EdgeS005G003082P00AtanArgument : Rat := ((9500253771692241786399 : Rat) / 9163955391050000000000)
theorem q11EdgeS005G003082P00U_exact : q11EdgeS005G003082X - pinnedEdge 0 = q11EdgeS005G003082P00U := by
  have hBridge1 : q11EdgeS005G003082X = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11550944818861006287649 : Int) * 32 - (8 : Int) * 8202764188675058005000) * (8202764188675058005000 : Int) = (9500253771692241786399 : Int) * 8202764188675058005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082X - pinnedEdge 0) = N3.frac (9500253771692241786399) (8202764188675058005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G003082P00U = N3.frac (9500253771692241786399) (8202764188675058005000) := by simp only [q11EdgeS005G003082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9500253771692241786399 : Int) * 8202764188675058005000 = (9500253771692241786399 : Int) * 8202764188675058005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G003082X - pinnedEdge 0) = q11EdgeS005G003082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G003082P00LogArgument_exact : q11EdgeS005G003082P00U ^ 2 + q11EdgeS005G003082Y ^ 2 = q11EdgeS005G003082P00LogArgument := by
  have hBridge1 : q11EdgeS005G003082P00U = N3.frac (9500253771692241786399) (8202764188675058005000) := by simp only [q11EdgeS005G003082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9500253771692241786399 : Int) * (9500253771692241786399 : Int) * (67285340335009982600929153190114580025000000 : Int) = (90254821726552665724840951212094878741387201 : Int) * 8202764188675058005000 * 8202764188675058005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P00U * q11EdgeS005G003082P00U) = N3.frac (90254821726552665724840951212094878741387201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P00U ^ 2) = (q11EdgeS005G003082P00U * q11EdgeS005G003082P00U) := pow_two q11EdgeS005G003082P00U
  have hBridge8 : (q11EdgeS005G003082P00U ^ 2) = N3.frac (90254821726552665724840951212094878741387201) (67285340335009982600929153190114580025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2691413613400399304037166127604583201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1832791078210000000 : Int) * (1832791078210000000 : Int) * (2691413613400399304037166127604583201 : Int) = (3359123136366174336804100000000000000 : Int) * 1640552837735011601 * 1640552837735011601 := by decide +kernel
  have hBridge14 : (q11EdgeS005G003082Y * q11EdgeS005G003082Y) = N3.frac (3359123136366174336804100000000000000) (2691413613400399304037166127604583201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G003082Y ^ 2) = (q11EdgeS005G003082Y * q11EdgeS005G003082Y) := pow_two q11EdgeS005G003082Y
  have hBridge16 : (q11EdgeS005G003082Y ^ 2) = N3.frac (3359123136366174336804100000000000000) (2691413613400399304037166127604583201) := hBridge15.trans hBridge14
  have hInt17 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2691413613400399304037166127604583201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((90254821726552665724840951212094878741387201 : Int) * 2691413613400399304037166127604583201 + (3359123136366174336804100000000000000 : Int) * 67285340335009982600929153190114580025000000) * (67285340335009982600929153190114580025000000 : Int) = (174232900135707024144943451212094878741387201 : Int) * 67285340335009982600929153190114580025000000 * 2691413613400399304037166127604583201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G003082P00U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = N3.frac (174232900135707024144943451212094878741387201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082P00LogArgument = N3.frac (174232900135707024144943451212094878741387201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (174232900135707024144943451212094878741387201 : Int) * 67285340335009982600929153190114580025000000 = (174232900135707024144943451212094878741387201 : Int) * 67285340335009982600929153190114580025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G003082P00U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = q11EdgeS005G003082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G003082P00AtanArgument_exact : q11EdgeS005G003082P00U / q11EdgeS005G003082Y = q11EdgeS005G003082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G003082P00U = N3.frac (9500253771692241786399) (8202764188675058005000) := by simp only [q11EdgeS005G003082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1832791078210000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (9500253771692241786399 : Int) * 1640552837735011601 * (9163955391050000000000 : Int) = (9500253771692241786399 : Int) * 8202764188675058005000 * (1832791078210000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P00U / q11EdgeS005G003082Y) = N3.frac (9500253771692241786399) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G003082P00AtanArgument = N3.frac (9500253771692241786399) (9163955391050000000000) := by simp only [q11EdgeS005G003082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9500253771692241786399 : Int) * 9163955391050000000000 = (9500253771692241786399 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P00U / q11EdgeS005G003082Y) = q11EdgeS005G003082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G003082P00LogK : Int := 1
def q11EdgeS005G003082P00LogDown : Rat := ((88973271651 : Rat) / 68719476736)
def q11EdgeS005G003082P00LogUp : Rat := ((1423572346417 : Rat) / 1099511627776)
def q11EdgeS005G003082P00LogY : Rat := ((20253794915 : Rat) / 157692748387)
theorem q11EdgeS005G003082P00LogK_exact : logRed q11EdgeS005G003082P00LogArgument = q11EdgeS005G003082P00LogK := by
  have hBridge1 : q11EdgeS005G003082P00LogArgument = N3.frac (174232900135707024144943451212094878741387201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (67285340335009982600929153190114580025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (27672323288900911052697859510266845859452801 : Int) * 174232900135707024144943451212094878741387201 + (-71656457649057633651136238809012097993137981 : Int) * 67285340335009982600929153190114580025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G003082P00LogArgument.num = (174232900135707024144943451212094878741387201 : Int) ∧ q11EdgeS005G003082P00LogArgument.den = (67285340335009982600929153190114580025000000 : Nat) := N3.canonical hInt2 (27672323288900911052697859510266845859452801) (-71656457649057633651136238809012097993137981) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 174232900135707024144943451212094878741387201 := by decide +kernel
  have hInt6 : (174232900135707024144943451212094878741387201 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 174232900135707024144943451212094878741387201 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 67285340335009982600929153190114580025000000 := by decide +kernel
  have hInt9 : (67285340335009982600929153190114580025000000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 67285340335009982600929153190114580025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (134570680670019965201858306380229160050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (174232900135707024144943451212094878741387201 : Int) * 1 * (134570680670019965201858306380229160050000000 : Int) = (174232900135707024144943451212094878741387201 : Int) * 67285340335009982600929153190114580025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P00LogArgument / pow2z (1 : Int)) = N3.frac (174232900135707024144943451212094878741387201) (134570680670019965201858306380229160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (134570680670019965201858306380229160050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (174232900135707024144943451212094878741387201 : Int) * 3 ≤ (4 : Int) * 134570680670019965201858306380229160050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G003082P00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (134570680670019965201858306380229160050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 134570680670019965201858306380229160050000000 ≤ (174232900135707024144943451212094878741387201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G003082P00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 145 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G003082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G003082P00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 174232900135707024144943451212094878741387201 : Int) - (Nat.log2 67285340335009982600929153190114580025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G003082P00LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G003082P00LogDown_exact : rdn (q11EdgeS005G003082P00LogArgument / pow2z q11EdgeS005G003082P00LogK) = q11EdgeS005G003082P00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G003082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P00LogArgument = N3.frac (174232900135707024144943451212094878741387201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (134570680670019965201858306380229160050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (174232900135707024144943451212094878741387201 : Int) * 1 * (134570680670019965201858306380229160050000000 : Int) = (174232900135707024144943451212094878741387201 : Int) * 67285340335009982600929153190114580025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P00LogArgument / pow2z q11EdgeS005G003082P00LogK) = N3.frac (174232900135707024144943451212094878741387201) (134570680670019965201858306380229160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (134570680670019965201858306380229160050000000 : Nat) := by decide +kernel
  have hInt17 : (1423572346416 : Int) * 134570680670019965201858306380229160050000000 ≤ (174232900135707024144943451212094878741387201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (174232900135707024144943451212094878741387201 : Int) * 1099511627776 < ((1423572346416 : Int)+1) * 134570680670019965201858306380229160050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G003082P00LogArgument / pow2z q11EdgeS005G003082P00LogK)) = N3.frac (1423572346416) 1099511627776 := root129_rdn_cert (1423572346416 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P00LogDown = N3.frac (88973271651) (68719476736) := by simp only [q11EdgeS005G003082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1423572346416 : Int) * 68719476736 = (88973271651 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G003082P00LogArgument / pow2z q11EdgeS005G003082P00LogK)) = q11EdgeS005G003082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P00LogUp_exact : rup (q11EdgeS005G003082P00LogArgument / pow2z q11EdgeS005G003082P00LogK) = q11EdgeS005G003082P00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G003082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P00LogArgument = N3.frac (174232900135707024144943451212094878741387201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (134570680670019965201858306380229160050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (174232900135707024144943451212094878741387201 : Int) * 1 * (134570680670019965201858306380229160050000000 : Int) = (174232900135707024144943451212094878741387201 : Int) * 67285340335009982600929153190114580025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P00LogArgument / pow2z q11EdgeS005G003082P00LogK) = N3.frac (174232900135707024144943451212094878741387201) (134570680670019965201858306380229160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (134570680670019965201858306380229160050000000 : Nat) := by decide +kernel
  have hInt17 : ((1423572346417 : Int)-1) * 134570680670019965201858306380229160050000000 < (174232900135707024144943451212094878741387201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (174232900135707024144943451212094878741387201 : Int) * 1099511627776 ≤ (1423572346417 : Int) * 134570680670019965201858306380229160050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G003082P00LogArgument / pow2z q11EdgeS005G003082P00LogK)) = N3.frac (1423572346417) 1099511627776 := root129_rup_cert (1423572346417 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P00LogUp = N3.frac (1423572346417) (1099511627776) := by simp only [q11EdgeS005G003082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1423572346417 : Int) * 1099511627776 = (1423572346417 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G003082P00LogArgument / pow2z q11EdgeS005G003082P00LogK)) = q11EdgeS005G003082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P00LogY_exact : logCoordinate q11EdgeS005G003082P00LogDown = q11EdgeS005G003082P00LogY := by
  have hBridge1 : q11EdgeS005G003082P00LogDown = N3.frac (88973271651) (68719476736) := by simp only [q11EdgeS005G003082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((88973271651 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (20253794915 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082P00LogDown - (1 : Rat)) = N3.frac (20253794915) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((88973271651 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (157692748387 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P00LogDown + (1 : Rat)) = N3.frac (157692748387) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20253794915 : Int) * 68719476736 * (157692748387 : Int) = (20253794915 : Int) * 68719476736 * (157692748387 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G003082P00LogDown - (1 : Rat)) / (q11EdgeS005G003082P00LogDown + (1 : Rat))) = N3.frac (20253794915) (157692748387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G003082P00LogDown = ((q11EdgeS005G003082P00LogDown - (1 : Rat)) / (q11EdgeS005G003082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G003082P00LogDown = N3.frac (20253794915) (157692748387) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G003082P00LogY = N3.frac (20253794915) (157692748387) := by simp only [q11EdgeS005G003082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20253794915 : Int) * 157692748387 = (20253794915 : Int) * 157692748387 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G003082P00LogDown = q11EdgeS005G003082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G003082P00LogH0 : Rat := ((6626066718090942603916706379513367342317666782761863403601248474590781371552803601317648440331954956896077178810332 : Rat) / 6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357)
def q11EdgeS005G003082P00LogH1 : Rat := ((89214204691868257191775802423532056028314813676263937118496459768669493855633750567128029991 : Rat) / 264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453)
def q11EdgeS005G003082P00LogH2 : Rat := ((10783426329475066208609314759714696502811525251223501442750290229282912 : Rat) / 53281148003433648566743851416571502862994576178842788252536425588745185)
def q11EdgeS005G003082P00LogH3 : Rat := ((62014482200103859168438640787919709236813835039 : Rat) / 428528908215313273089596504512606368724646047173)
def q11EdgeS005G003082P00LogH4 : Rat := ((277228977708432520834484 : Rat) / 2461833286490723419075131)
def q11EdgeS005G003082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P00LogP1 : Rat := ((410216208458879857225 : Rat) / 24867002893845691101769)
def q11EdgeS005G003082P00LogP2 : Rat := ((168277337682379174127412528966836384700625 : Rat) / 618367832922529975598263354275045265114929361)
def q11EdgeS005G003082P00LogP3 : Rat := ((69030091433620173918612144306366254739297659701357974368265625 : Rat) / 15376954690745641722003997522820058546318781003995032684714697139609)
def q11EdgeS005G003082P00LogP4 : Rat := ((28317262377469469958481895432758764827773158179292370376446903640974939570875390625 : Rat) / 382378776793305946782483582573547724465434543758547336754795517832015366118260088019868321)
def q11EdgeS005G003082P00LogP5 : Rat := ((11616200006420811918914415012423418340344599624529398839158605194817907779357562912792552018266103515625 : Rat) / 9508614149064314570713536724499793871092305541724207892427463113083262887752887750150789466372874010948790159849)
def q11EdgeS005G003082P00LogP6 : Rat := ((4765153523333961318101701059554632599869069880516450109323084080715484870669944965872010651222069115300491423307070556640625 : Rat) / 236450735561244394049014073392145649303380905070353255302206287798178071091647585182281151064564588986690113978309323962477286436672881)
theorem q11EdgeS005G003082P00LogH6_exact : hsum (q11EdgeS005G003082P00LogY ^ 2) 6 0 = q11EdgeS005G003082P00LogH6 := by
  have hBridge1 : q11EdgeS005G003082P00LogY = N3.frac (20253794915) (157692748387) := by simp only [q11EdgeS005G003082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20253794915 : Int) * (20253794915 : Int) * (24867002893845691101769 : Int) = (410216208458879857225 : Int) * 157692748387 * 157692748387 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) = N3.frac (410216208458879857225) (24867002893845691101769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P00LogY ^ 2) = (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) := pow_two q11EdgeS005G003082P00LogY
  have hBridge8 : (q11EdgeS005G003082P00LogY ^ 2) = N3.frac (410216208458879857225) (24867002893845691101769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G003082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G003082P00LogH5_exact : hsum (q11EdgeS005G003082P00LogY ^ 2) 5 1 = q11EdgeS005G003082P00LogH5 := by
  have hBridge1 : q11EdgeS005G003082P00LogY = N3.frac (20253794915) (157692748387) := by simp only [q11EdgeS005G003082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20253794915 : Int) * (20253794915 : Int) * (24867002893845691101769 : Int) = (410216208458879857225 : Int) * 157692748387 * 157692748387 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) = N3.frac (410216208458879857225) (24867002893845691101769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P00LogY ^ 2) = (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) := pow_two q11EdgeS005G003082P00LogY
  have hBridge8 : (q11EdgeS005G003082P00LogY ^ 2) = N3.frac (410216208458879857225) (24867002893845691101769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (410216208458879857225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24867002893845691101769 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH6)) = q11EdgeS005G003082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P00LogY ^ 2) 5 0 q11EdgeS005G003082P00LogH6 q11EdgeS005G003082P00LogH5 q11EdgeS005G003082P00LogH6_exact hBridge32
theorem q11EdgeS005G003082P00LogH4_exact : hsum (q11EdgeS005G003082P00LogY ^ 2) 4 2 = q11EdgeS005G003082P00LogH4 := by
  have hBridge1 : q11EdgeS005G003082P00LogY = N3.frac (20253794915) (157692748387) := by simp only [q11EdgeS005G003082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20253794915 : Int) * (20253794915 : Int) * (24867002893845691101769 : Int) = (410216208458879857225 : Int) * 157692748387 * 157692748387 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) = N3.frac (410216208458879857225) (24867002893845691101769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P00LogY ^ 2) = (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) := pow_two q11EdgeS005G003082P00LogY
  have hBridge8 : (q11EdgeS005G003082P00LogY ^ 2) = N3.frac (410216208458879857225) (24867002893845691101769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P00LogH4 = N3.frac (277228977708432520834484) (2461833286490723419075131) := by simp only [q11EdgeS005G003082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (273537031832302602119459 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (410216208458879857225 : Int) * (1 : Int) * (273537031832302602119459 : Int) = (410216208458879857225 : Int) * 24867002893845691101769 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH5) = N3.frac (410216208458879857225) (273537031832302602119459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (273537031832302602119459 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2461833286490723419075131 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 273537031832302602119459 + (410216208458879857225 : Int) * 9) * (2461833286490723419075131 : Int) = (277228977708432520834484 : Int) * 9 * 273537031832302602119459 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH5)) = N3.frac (277228977708432520834484) (2461833286490723419075131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2461833286490723419075131 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2461833286490723419075131 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (277228977708432520834484 : Int) * 2461833286490723419075131 = (277228977708432520834484 : Int) * 2461833286490723419075131 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH5)) = q11EdgeS005G003082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P00LogY ^ 2) 4 1 q11EdgeS005G003082P00LogH5 q11EdgeS005G003082P00LogH4 q11EdgeS005G003082P00LogH5_exact hBridge32
theorem q11EdgeS005G003082P00LogH3_exact : hsum (q11EdgeS005G003082P00LogY ^ 2) 3 3 = q11EdgeS005G003082P00LogH3 := by
  have hBridge1 : q11EdgeS005G003082P00LogY = N3.frac (20253794915) (157692748387) := by simp only [q11EdgeS005G003082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20253794915 : Int) * (20253794915 : Int) * (24867002893845691101769 : Int) = (410216208458879857225 : Int) * 157692748387 * 157692748387 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) = N3.frac (410216208458879857225) (24867002893845691101769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P00LogY ^ 2) = (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) := pow_two q11EdgeS005G003082P00LogY
  have hBridge8 : (q11EdgeS005G003082P00LogY ^ 2) = N3.frac (410216208458879857225) (24867002893845691101769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P00LogH3 = N3.frac (62014482200103859168438640787919709236813835039) (428528908215313273089596504512606368724646047173) := by simp only [q11EdgeS005G003082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P00LogH4 = N3.frac (277228977708432520834484) (2461833286490723419075131) := by simp only [q11EdgeS005G003082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2461833286490723419075131 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (61218415459330467584228072073229481246378006739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (410216208458879857225 : Int) * (277228977708432520834484 : Int) * (61218415459330467584228072073229481246378006739 : Int) = (113723820110484512030081244955746855776546900 : Int) * 24867002893845691101769 * 2461833286490723419075131 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH4) = N3.frac (113723820110484512030081244955746855776546900) (61218415459330467584228072073229481246378006739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61218415459330467584228072073229481246378006739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (428528908215313273089596504512606368724646047173 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 61218415459330467584228072073229481246378006739 + (113723820110484512030081244955746855776546900 : Int) * 7) * (428528908215313273089596504512606368724646047173 : Int) = (62014482200103859168438640787919709236813835039 : Int) * 7 * 61218415459330467584228072073229481246378006739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH4)) = N3.frac (62014482200103859168438640787919709236813835039) (428528908215313273089596504512606368724646047173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (428528908215313273089596504512606368724646047173 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (428528908215313273089596504512606368724646047173 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (62014482200103859168438640787919709236813835039 : Int) * 428528908215313273089596504512606368724646047173 = (62014482200103859168438640787919709236813835039 : Int) * 428528908215313273089596504512606368724646047173 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH4)) = q11EdgeS005G003082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P00LogY ^ 2) 3 2 q11EdgeS005G003082P00LogH4 q11EdgeS005G003082P00LogH3 q11EdgeS005G003082P00LogH4_exact hBridge32
theorem q11EdgeS005G003082P00LogH2_exact : hsum (q11EdgeS005G003082P00LogY ^ 2) 2 4 = q11EdgeS005G003082P00LogH2 := by
  have hBridge1 : q11EdgeS005G003082P00LogY = N3.frac (20253794915) (157692748387) := by simp only [q11EdgeS005G003082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20253794915 : Int) * (20253794915 : Int) * (24867002893845691101769 : Int) = (410216208458879857225 : Int) * 157692748387 * 157692748387 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) = N3.frac (410216208458879857225) (24867002893845691101769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P00LogY ^ 2) = (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) := pow_two q11EdgeS005G003082P00LogY
  have hBridge8 : (q11EdgeS005G003082P00LogY ^ 2) = N3.frac (410216208458879857225) (24867002893845691101769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P00LogH2 = N3.frac (10783426329475066208609314759714696502811525251223501442750290229282912) (53281148003433648566743851416571502862994576178842788252536425588745185) := by simp only [q11EdgeS005G003082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P00LogH3 = N3.frac (62014482200103859168438640787919709236813835039) (428528908215313273089596504512606368724646047173) := by simp only [q11EdgeS005G003082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (428528908215313273089596504512606368724646047173 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10656229600686729713348770283314300572598915235768557650507285117749037 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (410216208458879857225 : Int) * (62014482200103859168438640787919709236813835039 : Int) * (10656229600686729713348770283314300572598915235768557650507285117749037 : Int) = (25439345757667299052108895280079186042522003090988758448601022306775 : Int) * 24867002893845691101769 * 428528908215313273089596504512606368724646047173 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH3) = N3.frac (25439345757667299052108895280079186042522003090988758448601022306775) (10656229600686729713348770283314300572598915235768557650507285117749037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10656229600686729713348770283314300572598915235768557650507285117749037 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (53281148003433648566743851416571502862994576178842788252536425588745185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10656229600686729713348770283314300572598915235768557650507285117749037 + (25439345757667299052108895280079186042522003090988758448601022306775 : Int) * 5) * (53281148003433648566743851416571502862994576178842788252536425588745185 : Int) = (10783426329475066208609314759714696502811525251223501442750290229282912 : Int) * 5 * 10656229600686729713348770283314300572598915235768557650507285117749037 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH3)) = N3.frac (10783426329475066208609314759714696502811525251223501442750290229282912) (53281148003433648566743851416571502862994576178842788252536425588745185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53281148003433648566743851416571502862994576178842788252536425588745185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (53281148003433648566743851416571502862994576178842788252536425588745185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10783426329475066208609314759714696502811525251223501442750290229282912 : Int) * 53281148003433648566743851416571502862994576178842788252536425588745185 = (10783426329475066208609314759714696502811525251223501442750290229282912 : Int) * 53281148003433648566743851416571502862994576178842788252536425588745185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH3)) = q11EdgeS005G003082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P00LogY ^ 2) 2 3 q11EdgeS005G003082P00LogH3 q11EdgeS005G003082P00LogH2 q11EdgeS005G003082P00LogH3_exact hBridge32
theorem q11EdgeS005G003082P00LogH1_exact : hsum (q11EdgeS005G003082P00LogY ^ 2) 1 5 = q11EdgeS005G003082P00LogH1 := by
  have hBridge1 : q11EdgeS005G003082P00LogY = N3.frac (20253794915) (157692748387) := by simp only [q11EdgeS005G003082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20253794915 : Int) * (20253794915 : Int) * (24867002893845691101769 : Int) = (410216208458879857225 : Int) * 157692748387 * 157692748387 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) = N3.frac (410216208458879857225) (24867002893845691101769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P00LogY ^ 2) = (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) := pow_two q11EdgeS005G003082P00LogY
  have hBridge8 : (q11EdgeS005G003082P00LogY ^ 2) = N3.frac (410216208458879857225) (24867002893845691101769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P00LogH1 = N3.frac (89214204691868257191775802423532056028314813676263937118496459768669493855633750567128029991) (264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453) := by simp only [q11EdgeS005G003082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P00LogH2 = N3.frac (10783426329475066208609314759714696502811525251223501442750290229282912) (53281148003433648566743851416571502862994576178842788252536425588745185) := by simp only [q11EdgeS005G003082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (53281148003433648566743851416571502862994576178842788252536425588745185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (410216208458879857225 : Int) * (10783426329475066208609314759714696502811525251223501442750290229282912 : Int) * (264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453 : Int) = (884707252614583485022094849042531676799434068039502328138695149473944282315670234538447840 : Int) * 24867002893845691101769 * 53281148003433648566743851416571502862994576178842788252536425588745185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH2) = N3.frac (884707252614583485022094849042531676799434068039502328138695149473944282315670234538447840) (264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453 + (884707252614583485022094849042531676799434068039502328138695149473944282315670234538447840 : Int) * 3) * (264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453 : Int) = (89214204691868257191775802423532056028314813676263937118496459768669493855633750567128029991 : Int) * 3 * 264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH2)) = N3.frac (89214204691868257191775802423532056028314813676263937118496459768669493855633750567128029991) (264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (89214204691868257191775802423532056028314813676263937118496459768669493855633750567128029991 : Int) * 264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453 = (89214204691868257191775802423532056028314813676263937118496459768669493855633750567128029991 : Int) * 264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH2)) = q11EdgeS005G003082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P00LogY ^ 2) 1 4 q11EdgeS005G003082P00LogH2 q11EdgeS005G003082P00LogH1 q11EdgeS005G003082P00LogH2_exact hBridge32
theorem q11EdgeS005G003082P00LogH0_exact : hsum (q11EdgeS005G003082P00LogY ^ 2) 0 6 = q11EdgeS005G003082P00LogH0 := by
  have hBridge1 : q11EdgeS005G003082P00LogY = N3.frac (20253794915) (157692748387) := by simp only [q11EdgeS005G003082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (20253794915 : Int) * (20253794915 : Int) * (24867002893845691101769 : Int) = (410216208458879857225 : Int) * 157692748387 * 157692748387 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) = N3.frac (410216208458879857225) (24867002893845691101769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P00LogY ^ 2) = (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) := pow_two q11EdgeS005G003082P00LogY
  have hBridge8 : (q11EdgeS005G003082P00LogY ^ 2) = N3.frac (410216208458879857225) (24867002893845691101769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P00LogH0 = N3.frac (6626066718090942603916706379513367342317666782761863403601248474590781371552803601317648440331954956896077178810332) (6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357) := by simp only [q11EdgeS005G003082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P00LogH1 = N3.frac (89214204691868257191775802423532056028314813676263937118496459768669493855633750567128029991) (264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453) := by simp only [q11EdgeS005G003082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (410216208458879857225 : Int) * (89214204691868257191775802423532056028314813676263937118496459768669493855633750567128029991 : Int) * (6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357 : Int) = (36597112789372606412225429435010189650699042346987334149016537224080190340052390463151340135553267308565598034975 : Int) * 24867002893845691101769 * 264988492317761021120261122723468573054546138824673304371073293857586648719954240997768746453 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH1) = N3.frac (36597112789372606412225429435010189650699042346987334149016537224080190340052390463151340135553267308565598034975) (6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357 + (36597112789372606412225429435010189650699042346987334149016537224080190340052390463151340135553267308565598034975 : Int) * 1) * (6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357 : Int) = (6626066718090942603916706379513367342317666782761863403601248474590781371552803601317648440331954956896077178810332 : Int) * 1 * 6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH1)) = N3.frac (6626066718090942603916706379513367342317666782761863403601248474590781371552803601317648440331954956896077178810332) (6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6626066718090942603916706379513367342317666782761863403601248474590781371552803601317648440331954956896077178810332 : Int) * 6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357 = (6626066718090942603916706379513367342317666782761863403601248474590781371552803601317648440331954956896077178810332 : Int) * 6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P00LogY ^ 2) * q11EdgeS005G003082P00LogH1)) = q11EdgeS005G003082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P00LogY ^ 2) 0 5 q11EdgeS005G003082P00LogH1 q11EdgeS005G003082P00LogH0 q11EdgeS005G003082P00LogH1_exact hBridge32
theorem q11EdgeS005G003082P00LogP0_exact : (q11EdgeS005G003082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P00LogP0 := by
  have hBridge1 : q11EdgeS005G003082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G003082P00LogP1_exact : (q11EdgeS005G003082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P00LogP1 := by
  have hBridge1 : q11EdgeS005G003082P00LogP1 = N3.frac (410216208458879857225) (24867002893845691101769) := by simp only [q11EdgeS005G003082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P00LogY = N3.frac (20253794915) (157692748387) := by simp only [q11EdgeS005G003082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20253794915 : Int) * (20253794915 : Int) * (24867002893845691101769 : Int) = (410216208458879857225 : Int) * 157692748387 * 157692748387 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) = N3.frac (410216208458879857225) (24867002893845691101769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P00LogY ^ 2) = (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) := pow_two q11EdgeS005G003082P00LogY
  have hBridge10 : (q11EdgeS005G003082P00LogY ^ 2) = N3.frac (410216208458879857225) (24867002893845691101769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (410216208458879857225 : Int) * (24867002893845691101769 : Int) = (410216208458879857225 : Int) * 1 * 24867002893845691101769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P00LogP0 * (q11EdgeS005G003082P00LogY ^ 2)) = N3.frac (410216208458879857225) (24867002893845691101769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (410216208458879857225 : Int) * 24867002893845691101769 = (410216208458879857225 : Int) * 24867002893845691101769 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P00LogP0 * (q11EdgeS005G003082P00LogY ^ 2)) = q11EdgeS005G003082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P00LogY ^ 2) 0 q11EdgeS005G003082P00LogP0 q11EdgeS005G003082P00LogP1 q11EdgeS005G003082P00LogP0_exact hBridge19
theorem q11EdgeS005G003082P00LogP2_exact : (q11EdgeS005G003082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P00LogP2 := by
  have hBridge1 : q11EdgeS005G003082P00LogP2 = N3.frac (168277337682379174127412528966836384700625) (618367832922529975598263354275045265114929361) := by simp only [q11EdgeS005G003082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P00LogP1 = N3.frac (410216208458879857225) (24867002893845691101769) := by simp only [q11EdgeS005G003082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P00LogY = N3.frac (20253794915) (157692748387) := by simp only [q11EdgeS005G003082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20253794915 : Int) * (20253794915 : Int) * (24867002893845691101769 : Int) = (410216208458879857225 : Int) * 157692748387 * 157692748387 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) = N3.frac (410216208458879857225) (24867002893845691101769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P00LogY ^ 2) = (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) := pow_two q11EdgeS005G003082P00LogY
  have hBridge10 : (q11EdgeS005G003082P00LogY ^ 2) = N3.frac (410216208458879857225) (24867002893845691101769) := hBridge9.trans hBridge8
  have hInt11 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (618367832922529975598263354275045265114929361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (410216208458879857225 : Int) * (410216208458879857225 : Int) * (618367832922529975598263354275045265114929361 : Int) = (168277337682379174127412528966836384700625 : Int) * 24867002893845691101769 * 24867002893845691101769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P00LogP1 * (q11EdgeS005G003082P00LogY ^ 2)) = N3.frac (168277337682379174127412528966836384700625) (618367832922529975598263354275045265114929361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (618367832922529975598263354275045265114929361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (618367832922529975598263354275045265114929361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (168277337682379174127412528966836384700625 : Int) * 618367832922529975598263354275045265114929361 = (168277337682379174127412528966836384700625 : Int) * 618367832922529975598263354275045265114929361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P00LogP1 * (q11EdgeS005G003082P00LogY ^ 2)) = q11EdgeS005G003082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P00LogY ^ 2) 1 q11EdgeS005G003082P00LogP1 q11EdgeS005G003082P00LogP2 q11EdgeS005G003082P00LogP1_exact hBridge19
theorem q11EdgeS005G003082P00LogP3_exact : (q11EdgeS005G003082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P00LogP3 := by
  have hBridge1 : q11EdgeS005G003082P00LogP3 = N3.frac (69030091433620173918612144306366254739297659701357974368265625) (15376954690745641722003997522820058546318781003995032684714697139609) := by simp only [q11EdgeS005G003082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P00LogP2 = N3.frac (168277337682379174127412528966836384700625) (618367832922529975598263354275045265114929361) := by simp only [q11EdgeS005G003082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P00LogY = N3.frac (20253794915) (157692748387) := by simp only [q11EdgeS005G003082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20253794915 : Int) * (20253794915 : Int) * (24867002893845691101769 : Int) = (410216208458879857225 : Int) * 157692748387 * 157692748387 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) = N3.frac (410216208458879857225) (24867002893845691101769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P00LogY ^ 2) = (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) := pow_two q11EdgeS005G003082P00LogY
  have hBridge10 : (q11EdgeS005G003082P00LogY ^ 2) = N3.frac (410216208458879857225) (24867002893845691101769) := hBridge9.trans hBridge8
  have hInt11 : (618367832922529975598263354275045265114929361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15376954690745641722003997522820058546318781003995032684714697139609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (168277337682379174127412528966836384700625 : Int) * (410216208458879857225 : Int) * (15376954690745641722003997522820058546318781003995032684714697139609 : Int) = (69030091433620173918612144306366254739297659701357974368265625 : Int) * 618367832922529975598263354275045265114929361 * 24867002893845691101769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P00LogP2 * (q11EdgeS005G003082P00LogY ^ 2)) = N3.frac (69030091433620173918612144306366254739297659701357974368265625) (15376954690745641722003997522820058546318781003995032684714697139609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15376954690745641722003997522820058546318781003995032684714697139609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15376954690745641722003997522820058546318781003995032684714697139609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (69030091433620173918612144306366254739297659701357974368265625 : Int) * 15376954690745641722003997522820058546318781003995032684714697139609 = (69030091433620173918612144306366254739297659701357974368265625 : Int) * 15376954690745641722003997522820058546318781003995032684714697139609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P00LogP2 * (q11EdgeS005G003082P00LogY ^ 2)) = q11EdgeS005G003082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P00LogY ^ 2) 2 q11EdgeS005G003082P00LogP2 q11EdgeS005G003082P00LogP3 q11EdgeS005G003082P00LogP2_exact hBridge19
theorem q11EdgeS005G003082P00LogP4_exact : (q11EdgeS005G003082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P00LogP4 := by
  have hBridge1 : q11EdgeS005G003082P00LogP4 = N3.frac (28317262377469469958481895432758764827773158179292370376446903640974939570875390625) (382378776793305946782483582573547724465434543758547336754795517832015366118260088019868321) := by simp only [q11EdgeS005G003082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P00LogP3 = N3.frac (69030091433620173918612144306366254739297659701357974368265625) (15376954690745641722003997522820058546318781003995032684714697139609) := by simp only [q11EdgeS005G003082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P00LogY = N3.frac (20253794915) (157692748387) := by simp only [q11EdgeS005G003082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20253794915 : Int) * (20253794915 : Int) * (24867002893845691101769 : Int) = (410216208458879857225 : Int) * 157692748387 * 157692748387 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) = N3.frac (410216208458879857225) (24867002893845691101769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P00LogY ^ 2) = (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) := pow_two q11EdgeS005G003082P00LogY
  have hBridge10 : (q11EdgeS005G003082P00LogY ^ 2) = N3.frac (410216208458879857225) (24867002893845691101769) := hBridge9.trans hBridge8
  have hInt11 : (15376954690745641722003997522820058546318781003995032684714697139609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (382378776793305946782483582573547724465434543758547336754795517832015366118260088019868321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (69030091433620173918612144306366254739297659701357974368265625 : Int) * (410216208458879857225 : Int) * (382378776793305946782483582573547724465434543758547336754795517832015366118260088019868321 : Int) = (28317262377469469958481895432758764827773158179292370376446903640974939570875390625 : Int) * 15376954690745641722003997522820058546318781003995032684714697139609 * 24867002893845691101769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P00LogP3 * (q11EdgeS005G003082P00LogY ^ 2)) = N3.frac (28317262377469469958481895432758764827773158179292370376446903640974939570875390625) (382378776793305946782483582573547724465434543758547336754795517832015366118260088019868321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (382378776793305946782483582573547724465434543758547336754795517832015366118260088019868321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (382378776793305946782483582573547724465434543758547336754795517832015366118260088019868321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28317262377469469958481895432758764827773158179292370376446903640974939570875390625 : Int) * 382378776793305946782483582573547724465434543758547336754795517832015366118260088019868321 = (28317262377469469958481895432758764827773158179292370376446903640974939570875390625 : Int) * 382378776793305946782483582573547724465434543758547336754795517832015366118260088019868321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P00LogP3 * (q11EdgeS005G003082P00LogY ^ 2)) = q11EdgeS005G003082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P00LogY ^ 2) 3 q11EdgeS005G003082P00LogP3 q11EdgeS005G003082P00LogP4 q11EdgeS005G003082P00LogP3_exact hBridge19
theorem q11EdgeS005G003082P00LogP5_exact : (q11EdgeS005G003082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P00LogP5 := by
  have hBridge1 : q11EdgeS005G003082P00LogP5 = N3.frac (11616200006420811918914415012423418340344599624529398839158605194817907779357562912792552018266103515625) (9508614149064314570713536724499793871092305541724207892427463113083262887752887750150789466372874010948790159849) := by simp only [q11EdgeS005G003082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P00LogP4 = N3.frac (28317262377469469958481895432758764827773158179292370376446903640974939570875390625) (382378776793305946782483582573547724465434543758547336754795517832015366118260088019868321) := by simp only [q11EdgeS005G003082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P00LogY = N3.frac (20253794915) (157692748387) := by simp only [q11EdgeS005G003082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20253794915 : Int) * (20253794915 : Int) * (24867002893845691101769 : Int) = (410216208458879857225 : Int) * 157692748387 * 157692748387 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) = N3.frac (410216208458879857225) (24867002893845691101769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P00LogY ^ 2) = (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) := pow_two q11EdgeS005G003082P00LogY
  have hBridge10 : (q11EdgeS005G003082P00LogY ^ 2) = N3.frac (410216208458879857225) (24867002893845691101769) := hBridge9.trans hBridge8
  have hInt11 : (382378776793305946782483582573547724465434543758547336754795517832015366118260088019868321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9508614149064314570713536724499793871092305541724207892427463113083262887752887750150789466372874010948790159849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28317262377469469958481895432758764827773158179292370376446903640974939570875390625 : Int) * (410216208458879857225 : Int) * (9508614149064314570713536724499793871092305541724207892427463113083262887752887750150789466372874010948790159849 : Int) = (11616200006420811918914415012423418340344599624529398839158605194817907779357562912792552018266103515625 : Int) * 382378776793305946782483582573547724465434543758547336754795517832015366118260088019868321 * 24867002893845691101769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P00LogP4 * (q11EdgeS005G003082P00LogY ^ 2)) = N3.frac (11616200006420811918914415012423418340344599624529398839158605194817907779357562912792552018266103515625) (9508614149064314570713536724499793871092305541724207892427463113083262887752887750150789466372874010948790159849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9508614149064314570713536724499793871092305541724207892427463113083262887752887750150789466372874010948790159849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9508614149064314570713536724499793871092305541724207892427463113083262887752887750150789466372874010948790159849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11616200006420811918914415012423418340344599624529398839158605194817907779357562912792552018266103515625 : Int) * 9508614149064314570713536724499793871092305541724207892427463113083262887752887750150789466372874010948790159849 = (11616200006420811918914415012423418340344599624529398839158605194817907779357562912792552018266103515625 : Int) * 9508614149064314570713536724499793871092305541724207892427463113083262887752887750150789466372874010948790159849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P00LogP4 * (q11EdgeS005G003082P00LogY ^ 2)) = q11EdgeS005G003082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P00LogY ^ 2) 4 q11EdgeS005G003082P00LogP4 q11EdgeS005G003082P00LogP5 q11EdgeS005G003082P00LogP4_exact hBridge19
theorem q11EdgeS005G003082P00LogP6_exact : (q11EdgeS005G003082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P00LogP6 := by
  have hBridge1 : q11EdgeS005G003082P00LogP6 = N3.frac (4765153523333961318101701059554632599869069880516450109323084080715484870669944965872010651222069115300491423307070556640625) (236450735561244394049014073392145649303380905070353255302206287798178071091647585182281151064564588986690113978309323962477286436672881) := by simp only [q11EdgeS005G003082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P00LogP5 = N3.frac (11616200006420811918914415012423418340344599624529398839158605194817907779357562912792552018266103515625) (9508614149064314570713536724499793871092305541724207892427463113083262887752887750150789466372874010948790159849) := by simp only [q11EdgeS005G003082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P00LogY = N3.frac (20253794915) (157692748387) := by simp only [q11EdgeS005G003082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (20253794915 : Int) * (20253794915 : Int) * (24867002893845691101769 : Int) = (410216208458879857225 : Int) * 157692748387 * 157692748387 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) = N3.frac (410216208458879857225) (24867002893845691101769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P00LogY ^ 2) = (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) := pow_two q11EdgeS005G003082P00LogY
  have hBridge10 : (q11EdgeS005G003082P00LogY ^ 2) = N3.frac (410216208458879857225) (24867002893845691101769) := hBridge9.trans hBridge8
  have hInt11 : (9508614149064314570713536724499793871092305541724207892427463113083262887752887750150789466372874010948790159849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (236450735561244394049014073392145649303380905070353255302206287798178071091647585182281151064564588986690113978309323962477286436672881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11616200006420811918914415012423418340344599624529398839158605194817907779357562912792552018266103515625 : Int) * (410216208458879857225 : Int) * (236450735561244394049014073392145649303380905070353255302206287798178071091647585182281151064564588986690113978309323962477286436672881 : Int) = (4765153523333961318101701059554632599869069880516450109323084080715484870669944965872010651222069115300491423307070556640625 : Int) * 9508614149064314570713536724499793871092305541724207892427463113083262887752887750150789466372874010948790159849 * 24867002893845691101769 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P00LogP5 * (q11EdgeS005G003082P00LogY ^ 2)) = N3.frac (4765153523333961318101701059554632599869069880516450109323084080715484870669944965872010651222069115300491423307070556640625) (236450735561244394049014073392145649303380905070353255302206287798178071091647585182281151064564588986690113978309323962477286436672881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (236450735561244394049014073392145649303380905070353255302206287798178071091647585182281151064564588986690113978309323962477286436672881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (236450735561244394049014073392145649303380905070353255302206287798178071091647585182281151064564588986690113978309323962477286436672881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4765153523333961318101701059554632599869069880516450109323084080715484870669944965872010651222069115300491423307070556640625 : Int) * 236450735561244394049014073392145649303380905070353255302206287798178071091647585182281151064564588986690113978309323962477286436672881 = (4765153523333961318101701059554632599869069880516450109323084080715484870669944965872010651222069115300491423307070556640625 : Int) * 236450735561244394049014073392145649303380905070353255302206287798178071091647585182281151064564588986690113978309323962477286436672881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P00LogP5 * (q11EdgeS005G003082P00LogY ^ 2)) = q11EdgeS005G003082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P00LogY ^ 2) 5 q11EdgeS005G003082P00LogP5 q11EdgeS005G003082P00LogP6 q11EdgeS005G003082P00LogP5_exact hBridge19
def q11EdgeS005G003082P00LogPositive : QI := ⟨((523065456889 : Rat) / 549755813888), ((1046130913791 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G003082P00LogPositive_exact : logPos q11EdgeS005G003082P00LogArgument q11EdgeS005G003082P00LogK = q11EdgeS005G003082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G003082P00LogArgument q11EdgeS005G003082P00LogK q11EdgeS005G003082P00LogDown q11EdgeS005G003082P00LogUp q11EdgeS005G003082P00LogY q11EdgeS005G003082P00LogH0 q11EdgeS005G003082P00LogP6 q11EdgeS005G003082P00LogPositive
    q11EdgeS005G003082P00LogDown_exact q11EdgeS005G003082P00LogUp_exact q11EdgeS005G003082P00LogY_exact q11EdgeS005G003082P00LogH0_exact q11EdgeS005G003082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P00LogDown = N3.frac (88973271651) (68719476736) := by simp only [q11EdgeS005G003082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P00LogUp = N3.frac (1423572346417) (1099511627776) := by simp only [q11EdgeS005G003082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P00LogY = N3.frac (20253794915) (157692748387) := by simp only [q11EdgeS005G003082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G003082P00LogH0 = N3.frac (6626066718090942603916706379513367342317666782761863403601248474590781371552803601317648440331954956896077178810332) (6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357) := by simp only [q11EdgeS005G003082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P00LogP6 = N3.frac (4765153523333961318101701059554632599869069880516450109323084080715484870669944965872010651222069115300491423307070556640625) (236450735561244394049014073392145649303380905070353255302206287798178071091647585182281151064564588986690113978309323962477286436672881) := by simp only [q11EdgeS005G003082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (88973271651 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G003082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (157692748387 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 157692748387 ≤ (20253794915 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G003082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1039111572472604678872542332365741082409833889895488983011918347814732752721198068209307794488692299918905141524656997771099159 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (20253794915 : Int) * (6626066718090942603916706379513367342317666782761863403601248474590781371552803601317648440331954956896077178810332 : Int) * (1039111572472604678872542332365741082409833889895488983011918347814732752721198068209307794488692299918905141524656997771099159 : Int) = (134202996401321071818765046752935899652360623799366638659783559042318274449032899234361075280553030217990812147636248011061780 : Int) * 157692748387 * 6589469605301569997504480950078357152666967740414876069452231937366701181212751210854497100196401689587511580775357 := by decide +kernel
  have hBridge21 : (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogH0) = N3.frac (134202996401321071818765046752935899652360623799366638659783559042318274449032899234361075280553030217990812147636248011061780) (1039111572472604678872542332365741082409833889895488983011918347814732752721198068209307794488692299918905141524656997771099159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1039111572472604678872542332365741082409833889895488983011918347814732752721198068209307794488692299918905141524656997771099159 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1039111572472604678872542332365741082409833889895488983011918347814732752721198068209307794488692299918905141524656997771099159 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (134202996401321071818765046752935899652360623799366638659783559042318274449032899234361075280553030217990812147636248011061780 : Int) * (1039111572472604678872542332365741082409833889895488983011918347814732752721198068209307794488692299918905141524656997771099159 : Int) = (268405992802642143637530093505871799304721247598733277319567118084636548898065798468722150561106060435981624295272496022123560 : Int) * 1 * 1039111572472604678872542332365741082409833889895488983011918347814732752721198068209307794488692299918905141524656997771099159 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogH0)) = N3.frac (268405992802642143637530093505871799304721247598733277319567118084636548898065798468722150561106060435981624295272496022123560) (1039111572472604678872542332365741082409833889895488983011918347814732752721198068209307794488692299918905141524656997771099159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (236450735561244394049014073392145649303380905070353255302206287798178071091647585182281151064564588986690113978309323962477286436672881 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (37286566348780385459385456420849575457654786891679548421577189787727402801676181067425611085517120922788195435521883799271000559260784432959392947 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20253794915 : Int) * (4765153523333961318101701059554632599869069880516450109323084080715484870669944965872010651222069115300491423307070556640625 : Int) * (37286566348780385459385456420849575457654786891679548421577189787727402801676181067425611085517120922788195435521883799271000559260784432959392947 : Int) = (96512442200095719591374930372857729915921397211783734798059074446112737035334363993108377868547381983251641886377858123634110107421875 : Int) * 157692748387 * 236450735561244394049014073392145649303380905070353255302206287798178071091647585182281151064564588986690113978309323962477286436672881 := by decide +kernel
  have hBridge31 : (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogP6) = N3.frac (96512442200095719591374930372857729915921397211783734798059074446112737035334363993108377868547381983251641886377858123634110107421875) (37286566348780385459385456420849575457654786891679548421577189787727402801676181067425611085517120922788195435521883799271000559260784432959392947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (157692748387 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (20253794915 : Int) * (20253794915 : Int) * (24867002893845691101769 : Int) = (410216208458879857225 : Int) * 157692748387 * 157692748387 := by decide +kernel
  have hBridge36 : (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) = N3.frac (410216208458879857225) (24867002893845691101769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G003082P00LogY ^ 2) = (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogY) := pow_two q11EdgeS005G003082P00LogY
  have hBridge38 : (q11EdgeS005G003082P00LogY ^ 2) = N3.frac (410216208458879857225) (24867002893845691101769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 24867002893845691101769 - (410216208458879857225 : Int) * 1) * (24867002893845691101769 : Int) = (24456786685386811244544 : Int) * 1 * 24867002893845691101769 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G003082P00LogY ^ 2)) = N3.frac (24456786685386811244544) (24867002893845691101769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (37286566348780385459385456420849575457654786891679548421577189787727402801676181067425611085517120922788195435521883799271000559260784432959392947 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (24867002893845691101769 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (36671471962885065913545303309496834944834098111592450959458670425328767450632495628640643995285046425959071713831130260241451106228651392103350272 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (24456786685386811244544 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (96512442200095719591374930372857729915921397211783734798059074446112737035334363993108377868547381983251641886377858123634110107421875 : Int) * 24867002893845691101769 * (36671471962885065913545303309496834944834098111592450959458670425328767450632495628640643995285046425959071713831130260241451106228651392103350272 : Int) = (96512442200095719591374930372857729915921397211783734798059074446112737035334363993108377868547381983251641886377858123634110107421875 : Int) * 37286566348780385459385456420849575457654786891679548421577189787727402801676181067425611085517120922788195435521883799271000559260784432959392947 * (24456786685386811244544 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogP6) / ((1 : Rat) - (q11EdgeS005G003082P00LogY ^ 2))) = N3.frac (96512442200095719591374930372857729915921397211783734798059074446112737035334363993108377868547381983251641886377858123634110107421875) (36671471962885065913545303309496834944834098111592450959458670425328767450632495628640643995285046425959071713831130260241451106228651392103350272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (36671471962885065913545303309496834944834098111592450959458670425328767450632495628640643995285046425959071713831130260241451106228651392103350272 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (18335735981442532956772651654748417472417049055796225479729335212664383725316247814320321997642523212979535856915565130120725553114325696051675136 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (96512442200095719591374930372857729915921397211783734798059074446112737035334363993108377868547381983251641886377858123634110107421875 : Int) * (18335735981442532956772651654748417472417049055796225479729335212664383725316247814320321997642523212979535856915565130120725553114325696051675136 : Int) = (96512442200095719591374930372857729915921397211783734798059074446112737035334363993108377868547381983251641886377858123634110107421875 : Int) * 1 * 36671471962885065913545303309496834944834098111592450959458670425328767450632495628640643995285046425959071713831130260241451106228651392103350272 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogP6) / ((1 : Rat) - (q11EdgeS005G003082P00LogY ^ 2)))) = N3.frac (96512442200095719591374930372857729915921397211783734798059074446112737035334363993108377868547381983251641886377858123634110107421875) (18335735981442532956772651654748417472417049055796225479729335212664383725316247814320321997642523212979535856915565130120725553114325696051675136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G003082P00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G003082P00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G003082P00LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G003082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1423572346417 : Int) * 68719476736 - (88973271651 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge70 : (q11EdgeS005G003082P00LogUp - q11EdgeS005G003082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1423572346416 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (88973271651 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 68719476736 * (1423572346416 : Int) = (1 : Int) * 1099511627776 * (88973271651 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G003082P00LogUp - q11EdgeS005G003082P00LogDown) / q11EdgeS005G003082P00LogDown) = N3.frac (1) (1423572346416) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1039111572472604678872542332365741082409833889895488983011918347814732752721198068209307794488692299918905141524656997771099159 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (18335735981442532956772651654748417472417049055796225479729335212664383725316247814320321997642523212979535856915565130120725553114325696051675136 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((268405992802642143637530093505871799304721247598733277319567118084636548898065798468722150561106060435981624295272496022123560 : Int) * 18335735981442532956772651654748417472417049055796225479729335212664383725316247814320321997642523212979535856915565130120725553114325696051675136 - (96512442200095719591374930372857729915921397211783734798059074446112737035334363993108377868547381983251641886377858123634110107421875 : Int) * 1039111572472604678872542332365741082409833889895488983011918347814732752721198068209307794488692299918905141524656997771099159) * (385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856 : Int) = (99459819862423036705514071271810026723502682047069590950889935115514266974574431238150512054743382886872660540892864315727821475687464045340259665 : Int) * 1039111572472604678872542332365741082409833889895488983011918347814732752721198068209307794488692299918905141524656997771099159 * 18335735981442532956772651654748417472417049055796225479729335212664383725316247814320321997642523212979535856915565130120725553114325696051675136 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogP6) / ((1 : Rat) - (q11EdgeS005G003082P00LogY ^ 2))))) = N3.frac (99459819862423036705514071271810026723502682047069590950889935115514266974574431238150512054743382886872660540892864315727821475687464045340259665) (385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G003082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (183606365018030735059845774054392226658228888593540542161138553364730862727947809267390614485975736366543890473950799814479463870716495331328000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((99459819862423036705514071271810026723502682047069590950889935115514266974574431238150512054743382886872660540892864315727821475687464045340259665 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856) * (183606365018030735059845774054392226658228888593540542161138553364730862727947809267390614485975736366543890473950799814479463870716495331328000000000000000000000 : Int) = (174692372103700703756952786252887314873084186258082132215438259575181112938614286096276301832755466803646734744280803803658435088582743101130038014676665207968901 : Int) * 385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogP6) / ((1 : Rat) - (q11EdgeS005G003082P00LogY ^ 2))))) + ((q11EdgeS005G003082P00LogK : Rat) * L2.lo)) = N3.frac (174692372103700703756952786252887314873084186258082132215438259575181112938614286096276301832755466803646734744280803803658435088582743101130038014676665207968901) (183606365018030735059845774054392226658228888593540542161138553364730862727947809267390614485975736366543890473950799814479463870716495331328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1039111572472604678872542332365741082409833889895488983011918347814732752721198068209307794488692299918905141524656997771099159 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (18335735981442532956772651654748417472417049055796225479729335212664383725316247814320321997642523212979535856915565130120725553114325696051675136 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((268405992802642143637530093505871799304721247598733277319567118084636548898065798468722150561106060435981624295272496022123560 : Int) * 18335735981442532956772651654748417472417049055796225479729335212664383725316247814320321997642523212979535856915565130120725553114325696051675136 + (96512442200095719591374930372857729915921397211783734798059074446112737035334363993108377868547381983251641886377858123634110107421875 : Int) * 1039111572472604678872542332365741082409833889895488983011918347814732752721198068209307794488692299918905141524656997771099159) * (385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856 : Int) = (99459819866476559277918091494647773799162706703538289633784851977032748101311166193634555342453934757351650584189433274955691516880096669851978415 : Int) * 1039111572472604678872542332365741082409833889895488983011918347814732752721198068209307794488692299918905141524656997771099159 * 18335735981442532956772651654748417472417049055796225479729335212664383725316247814320321997642523212979535856915565130120725553114325696051675136 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogP6) / ((1 : Rat) - (q11EdgeS005G003082P00LogY ^ 2))))) = N3.frac (99459819866476559277918091494647773799162706703538289633784851977032748101311166193634555342453934757351650584189433274955691516880096669851978415) (385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1423572346416 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((99459819866476559277918091494647773799162706703538289633784851977032748101311166193634555342453934757351650584189433274955691516880096669851978415 : Int) * 1423572346416 + (1 : Int) * 385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856) * (385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856 : Int) = (99459819866747041109473544279598934494307338234432464023232948343091201972952780147568955385417410773116912552065719398287488691610061262693075631 : Int) * 385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856 * 1423572346416 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogP6) / ((1 : Rat) - (q11EdgeS005G003082P00LogY ^ 2))))) + ((q11EdgeS005G003082P00LogUp - q11EdgeS005G003082P00LogDown) / q11EdgeS005G003082P00LogDown)) = N3.frac (99459819866747041109473544279598934494307338234432464023232948343091201972952780147568955385417410773116912552065719398287488691610061262693075631) (385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G003082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (183606365018030735059845774054392226658228888593540542161138553364730862727947809267390614485975736366543890473950799814479463870716495331328000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((99459819866747041109473544279598934494307338234432464023232948343091201972952780147568955385417410773116912552065719398287488691610061262693075631 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856) * (183606365018030735059845774054392226658228888593540542161138553364730862727947809267390614485975736366543890473950799814479463870716495331328000000000000000000000 : Int) = (174692372105762549729178225068671388208205761552630448140685342885188520953604456073886124768291693596146743696003591694108072248367929909280020086846637074393979 : Int) * 385050455610293192092225684749716766920758030171720735074316039465952058231641204100726761950492987472570252995226867732535236615400839617085177856 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogP6) / ((1 : Rat) - (q11EdgeS005G003082P00LogY ^ 2))))) + ((q11EdgeS005G003082P00LogUp - q11EdgeS005G003082P00LogDown) / q11EdgeS005G003082P00LogDown)) + ((q11EdgeS005G003082P00LogK : Rat) * L2.hi)) = N3.frac (174692372105762549729178225068671388208205761552630448140685342885188520953604456073886124768291693596146743696003591694108072248367929909280020086846637074393979) (183606365018030735059845774054392226658228888593540542161138553364730862727947809267390614485975736366543890473950799814479463870716495331328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (183606365018030735059845774054392226658228888593540542161138553364730862727947809267390614485975736366543890473950799814479463870716495331328000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1046130913778 : Int) * 183606365018030735059845774054392226658228888593540542161138553364730862727947809267390614485975736366543890473950799814479463870716495331328000000000000000000000 ≤ (174692372103700703756952786252887314873084186258082132215438259575181112938614286096276301832755466803646734744280803803658435088582743101130038014676665207968901 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (174692372103700703756952786252887314873084186258082132215438259575181112938614286096276301832755466803646734744280803803658435088582743101130038014676665207968901 : Int) * 1099511627776 < ((1046130913778 : Int)+1) * 183606365018030735059845774054392226658228888593540542161138553364730862727947809267390614485975736366543890473950799814479463870716495331328000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogP6) / ((1 : Rat) - (q11EdgeS005G003082P00LogY ^ 2))))) + ((q11EdgeS005G003082P00LogK : Rat) * L2.lo))) = N3.frac (1046130913778) 1099511627776 := root129_rdn_cert (1046130913778 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (183606365018030735059845774054392226658228888593540542161138553364730862727947809267390614485975736366543890473950799814479463870716495331328000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1046130913791 : Int)-1) * 183606365018030735059845774054392226658228888593540542161138553364730862727947809267390614485975736366543890473950799814479463870716495331328000000000000000000000 < (174692372105762549729178225068671388208205761552630448140685342885188520953604456073886124768291693596146743696003591694108072248367929909280020086846637074393979 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (174692372105762549729178225068671388208205761552630448140685342885188520953604456073886124768291693596146743696003591694108072248367929909280020086846637074393979 : Int) * 1099511627776 ≤ (1046130913791 : Int) * 183606365018030735059845774054392226658228888593540542161138553364730862727947809267390614485975736366543890473950799814479463870716495331328000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogP6) / ((1 : Rat) - (q11EdgeS005G003082P00LogY ^ 2))))) + ((q11EdgeS005G003082P00LogUp - q11EdgeS005G003082P00LogDown) / q11EdgeS005G003082P00LogDown)) + ((q11EdgeS005G003082P00LogK : Rat) * L2.hi))) = N3.frac (1046130913791) 1099511627776 := root129_rup_cert (1046130913791 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G003082P00LogPositive.lo = N3.frac (523065456889) (549755813888) := by simp only [q11EdgeS005G003082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G003082P00LogPositive.hi = N3.frac (1046130913791) (1099511627776) := by simp only [q11EdgeS005G003082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1046130913778 : Int) * 549755813888 = (523065456889 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogP6) / ((1 : Rat) - (q11EdgeS005G003082P00LogY ^ 2))))) + ((q11EdgeS005G003082P00LogK : Rat) * L2.lo))) = q11EdgeS005G003082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1046130913791 : Int) * 1099511627776 = (1046130913791 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G003082P00LogY * q11EdgeS005G003082P00LogP6) / ((1 : Rat) - (q11EdgeS005G003082P00LogY ^ 2))))) + ((q11EdgeS005G003082P00LogUp - q11EdgeS005G003082P00LogDown) / q11EdgeS005G003082P00LogDown)) + ((q11EdgeS005G003082P00LogK : Rat) * L2.hi))) = q11EdgeS005G003082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G003082P00LogValue : QI := ⟨((523065456889 : Rat) / 549755813888), ((1046130913791 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G003082P00LogValue_exact : logI q11EdgeS005G003082P00LogArgument = q11EdgeS005G003082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G003082P00LogArgument q11EdgeS005G003082P00LogK q11EdgeS005G003082P00LogPositive q11EdgeS005G003082P00LogValue q11EdgeS005G003082P00LogK_exact q11EdgeS005G003082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P00LogArgument = N3.frac (174232900135707024144943451212094878741387201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (67285340335009982600929153190114580025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 67285340335009982600929153190114580025000000 < (174232900135707024144943451212094878741387201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G003082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P00LogPositive.lo = N3.frac (523065456889) (549755813888) := by simp only [q11EdgeS005G003082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G003082P00LogPositive.hi = N3.frac (1046130913791) (1099511627776) := by simp only [q11EdgeS005G003082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G003082P00LogValue.lo = N3.frac (523065456889) (549755813888) := by simp only [q11EdgeS005G003082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G003082P00LogValue.hi = N3.frac (1046130913791) (1099511627776) := by simp only [q11EdgeS005G003082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (523065456889 : Int) * 549755813888 = (523065456889 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082P00LogPositive.lo = q11EdgeS005G003082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1046130913791 : Int) * 1099511627776 = (1046130913791 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G003082P00LogPositive.hi = q11EdgeS005G003082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G003082P00AtanMagnitude : Rat := ((9500253771692241786399 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082P00AtanReduced : Rat := ((9163955391050000000000 : Rat) / 9500253771692241786399)
def q11EdgeS005G003082P00AtanRatio : Rat := ((8155060249123274640803 : Rat) / 65492881259918967145596)
def q11EdgeS005G003082P00AtanDown : Rat := ((68454642677 : Rat) / 549755813888)
def q11EdgeS005G003082P00AtanUp : Rat := ((136909285355 : Rat) / 1099511627776)
def q11EdgeS005G003082P00AtanIndex : Nat := 3
theorem q11EdgeS005G003082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G003082P00AtanArgument = q11EdgeS005G003082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G003082P00AtanArgument = N3.frac (9500253771692241786399) (9163955391050000000000) := by simp only [q11EdgeS005G003082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9163955391050000000000 ≤ (9500253771692241786399 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G003082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P00AtanMagnitude = N3.frac (9500253771692241786399) (9163955391050000000000) := by simp only [q11EdgeS005G003082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9500253771692241786399 : Int) * 9163955391050000000000 = (9500253771692241786399 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P00AtanArgument = q11EdgeS005G003082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082P00AtanMagnitude = q11EdgeS005G003082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G003082P00AtanMagnitude = N3.frac (9500253771692241786399) (9163955391050000000000) := by simp only [q11EdgeS005G003082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9163955391050000000000 < (9500253771692241786399 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G003082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9500253771692241786399 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9500253771692241786399 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9163955391050000000000 * (9500253771692241786399 : Int) = (9163955391050000000000 : Int) * 1 * (9500253771692241786399 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G003082P00AtanMagnitude) = N3.frac (9163955391050000000000) (9500253771692241786399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G003082P00AtanReduced = N3.frac (9163955391050000000000) (9500253771692241786399) := by simp only [q11EdgeS005G003082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (9500253771692241786399 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9500253771692241786399 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9163955391050000000000 : Int) * 9500253771692241786399 = (9163955391050000000000 : Int) * 9500253771692241786399 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G003082P00AtanMagnitude) = q11EdgeS005G003082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G003082P00AtanIndex_exact : atIdx q11EdgeS005G003082P00AtanReduced = q11EdgeS005G003082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G003082P00AtanReduced = N3.frac (9163955391050000000000) (9500253771692241786399) := by simp only [q11EdgeS005G003082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (9500253771692241786399 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 9500253771692241786399 ≤ (9163955391050000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (9500253771692241786399 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 9500253771692241786399 ≤ (9163955391050000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (9500253771692241786399 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 9500253771692241786399 ≤ (9163955391050000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G003082P00AtanIndex]
theorem q11EdgeS005G003082P00AtanRatio_exact : (q11EdgeS005G003082P00AtanReduced - (q11EdgeS005G003082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082P00AtanReduced * ((q11EdgeS005G003082P00AtanIndex : Rat) / 4)) = q11EdgeS005G003082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G003082P00AtanReduced = N3.frac (9163955391050000000000) (9500253771692241786399) := by simp only [q11EdgeS005G003082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G003082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G003082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G003082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G003082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9500253771692241786399 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (38001015086768967145596 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9163955391050000000000 : Int) * 4 - (3 : Int) * 9500253771692241786399) * (38001015086768967145596 : Int) = (8155060249123274640803 : Int) * 9500253771692241786399 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G003082P00AtanReduced - ((q11EdgeS005G003082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (8155060249123274640803) (38001015086768967145596) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9500253771692241786399 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3166751257230747262133 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9163955391050000000000 : Int) * (3 : Int) * (3166751257230747262133 : Int) = (2290988847762500000000 : Int) * 9500253771692241786399 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P00AtanReduced * ((q11EdgeS005G003082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (2290988847762500000000) (3166751257230747262133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3166751257230747262133 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3166751257230747262133 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3166751257230747262133 + (2290988847762500000000 : Int) * 1) * (3166751257230747262133 : Int) = (5457740104993247262133 : Int) * 1 * 3166751257230747262133 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G003082P00AtanReduced * ((q11EdgeS005G003082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5457740104993247262133) (3166751257230747262133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (38001015086768967145596 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3166751257230747262133 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (65492881259918967145596 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5457740104993247262133 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (8155060249123274640803 : Int) * 3166751257230747262133 * (65492881259918967145596 : Int) = (8155060249123274640803 : Int) * 38001015086768967145596 * (5457740104993247262133 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G003082P00AtanReduced - ((q11EdgeS005G003082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P00AtanReduced * ((q11EdgeS005G003082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8155060249123274640803) (65492881259918967145596) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G003082P00AtanRatio = N3.frac (8155060249123274640803) (65492881259918967145596) := by simp only [q11EdgeS005G003082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (65492881259918967145596 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (65492881259918967145596 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (8155060249123274640803 : Int) * 65492881259918967145596 = (8155060249123274640803 : Int) * 65492881259918967145596 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082P00AtanReduced - ((q11EdgeS005G003082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P00AtanReduced * ((q11EdgeS005G003082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082P00AtanDown_exact : rdn q11EdgeS005G003082P00AtanRatio = q11EdgeS005G003082P00AtanDown := by
  have hBridge1 : q11EdgeS005G003082P00AtanRatio = N3.frac (8155060249123274640803) (65492881259918967145596) := by simp only [q11EdgeS005G003082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (65492881259918967145596 : Nat) := by decide +kernel
  have hInt3 : (136909285354 : Int) * 65492881259918967145596 ≤ (8155060249123274640803 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (8155060249123274640803 : Int) * 1099511627776 < ((136909285354 : Int)+1) * 65492881259918967145596 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G003082P00AtanRatio) = N3.frac (136909285354) 1099511627776 := root129_rdn_cert (136909285354 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P00AtanDown = N3.frac (68454642677) (549755813888) := by simp only [q11EdgeS005G003082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (136909285354 : Int) * 549755813888 = (68454642677 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G003082P00AtanRatio) = q11EdgeS005G003082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G003082P00AtanUp_exact : rup q11EdgeS005G003082P00AtanRatio = q11EdgeS005G003082P00AtanUp := by
  have hBridge1 : q11EdgeS005G003082P00AtanRatio = N3.frac (8155060249123274640803) (65492881259918967145596) := by simp only [q11EdgeS005G003082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (65492881259918967145596 : Nat) := by decide +kernel
  have hInt3 : ((136909285355 : Int)-1) * 65492881259918967145596 < (8155060249123274640803 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (8155060249123274640803 : Int) * 1099511627776 ≤ (136909285355 : Int) * 65492881259918967145596 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G003082P00AtanRatio) = N3.frac (136909285355) 1099511627776 := root129_rup_cert (136909285355 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P00AtanUp = N3.frac (136909285355) (1099511627776) := by simp only [q11EdgeS005G003082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (136909285355 : Int) * 1099511627776 = (136909285355 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G003082P00AtanRatio) = q11EdgeS005G003082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G003082P00AtanH0 : Rat := ((8693045186086824668318344219228803185946645141383030521623028027286260195238483101152891901519981250592548390413588245757 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G003082P00AtanH1 : Rat := ((9548302218686716126077638007987829381262228340395940877187467124661082068700781060380110187810907 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G003082P00AtanH2 : Rat := ((18922283401454164375890991426998880686841883747520566752687316856454180237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G003082P00AtanH3 : Rat := ((8935372150259461796858410825467383927091036455695 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G003082P00AtanH4 : Rat := ((3282371661003908482905023 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G003082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P00AtanP1 : Rat := ((4686038104035749726329 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G003082P00AtanP2 : Rat := ((21958953112474963975571810123364598395816241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G003082P00AtanP3 : Rat := ((102900491009792105499799150144330274820649615629384487034323509289 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G003082P00AtanP4 : Rat := ((482195621795873907883166574553951282752482453048077231626083456893447062342732639370081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G003082P00AtanP5 : Rat := ((2259587057334676403836149028247187475484034909178680596876504312197022829286963656564891817025920246700562649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G003082P00AtanP6 : Rat := ((10588511050056305927802151232587809054466849670889987266220582790775198334767830788001827040150822258392085042972102775912069285521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G003082P00AtanH6_exact : hsum (-q11EdgeS005G003082P00AtanDown ^ 2) 6 0 = q11EdgeS005G003082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G003082P00AtanDown = N3.frac (68454642677) (549755813888) := by simp only [q11EdgeS005G003082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68454642677 : Int) * (68454642677 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4686038104035749726329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P00AtanDown ^ 2) = (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) := pow_two q11EdgeS005G003082P00AtanDown
  have hBridge8 : (q11EdgeS005G003082P00AtanDown ^ 2) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P00AtanDown ^ 2)) = N3.frac (-4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G003082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G003082P00AtanH5_exact : hsum (-q11EdgeS005G003082P00AtanDown ^ 2) 5 1 = q11EdgeS005G003082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G003082P00AtanDown = N3.frac (68454642677) (549755813888) := by simp only [q11EdgeS005G003082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68454642677 : Int) * (68454642677 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4686038104035749726329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P00AtanDown ^ 2) = (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) := pow_two q11EdgeS005G003082P00AtanDown
  have hBridge8 : (q11EdgeS005G003082P00AtanDown ^ 2) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P00AtanDown ^ 2)) = N3.frac (-4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4686038104035749726329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH6)) = q11EdgeS005G003082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P00AtanDown ^ 2) 5 0 q11EdgeS005G003082P00AtanH6 q11EdgeS005G003082P00AtanH5 q11EdgeS005G003082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b31ae3e94f52f66a : q11EdgeS005G003082P00AtanH4 = N3.frac (3282371661003908482905023) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P00AtanH4_exact : hsum (-q11EdgeS005G003082P00AtanDown ^ 2) 4 2 = q11EdgeS005G003082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G003082P00AtanDown = N3.frac (68454642677) (549755813888) := by simp only [q11EdgeS005G003082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68454642677 : Int) * (68454642677 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4686038104035749726329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P00AtanDown ^ 2) = (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) := pow_two q11EdgeS005G003082P00AtanDown
  have hBridge8 : (q11EdgeS005G003082P00AtanDown ^ 2) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P00AtanDown ^ 2)) = N3.frac (-4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P00AtanH4 = N3.frac (3282371661003908482905023) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b31ae3e94f52f66a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4686038104035749726329 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4686038104035749726329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH5) = N3.frac (-4686038104035749726329) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4686038104035749726329 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3282371661003908482905023 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH5)) = N3.frac (3282371661003908482905023) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3282371661003908482905023 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3282371661003908482905023 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH5)) = q11EdgeS005G003082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P00AtanDown ^ 2) 4 1 q11EdgeS005G003082P00AtanH5 q11EdgeS005G003082P00AtanH4 q11EdgeS005G003082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bf2bae5eb10804fc : q11EdgeS005G003082P00AtanH3 = N3.frac (8935372150259461796858410825467383927091036455695) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P00AtanH3_exact : hsum (-q11EdgeS005G003082P00AtanDown ^ 2) 3 3 = q11EdgeS005G003082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G003082P00AtanDown = N3.frac (68454642677) (549755813888) := by simp only [q11EdgeS005G003082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68454642677 : Int) * (68454642677 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4686038104035749726329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P00AtanDown ^ 2) = (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) := pow_two q11EdgeS005G003082P00AtanDown
  have hBridge8 : (q11EdgeS005G003082P00AtanDown ^ 2) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P00AtanDown ^ 2)) = N3.frac (-4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P00AtanH3 = N3.frac (8935372150259461796858410825467383927091036455695) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bf2bae5eb10804fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P00AtanH4 = N3.frac (3282371661003908482905023) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b31ae3e94f52f66a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4686038104035749726329 : Int) * (3282371661003908482905023 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-15381318675071429932412725280659608147149450567 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH4) = N3.frac (-15381318675071429932412725280659608147149450567) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-15381318675071429932412725280659608147149450567 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8935372150259461796858410825467383927091036455695 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH4)) = N3.frac (8935372150259461796858410825467383927091036455695) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8935372150259461796858410825467383927091036455695 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8935372150259461796858410825467383927091036455695 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH4)) = q11EdgeS005G003082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P00AtanDown ^ 2) 3 2 q11EdgeS005G003082P00AtanH4 q11EdgeS005G003082P00AtanH3 q11EdgeS005G003082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5bcfbc49f029e2a8 : q11EdgeS005G003082P00AtanH2 = N3.frac (18922283401454164375890991426998880686841883747520566752687316856454180237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P00AtanH2_exact : hsum (-q11EdgeS005G003082P00AtanDown ^ 2) 2 4 = q11EdgeS005G003082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G003082P00AtanDown = N3.frac (68454642677) (549755813888) := by simp only [q11EdgeS005G003082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68454642677 : Int) * (68454642677 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4686038104035749726329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P00AtanDown ^ 2) = (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) := pow_two q11EdgeS005G003082P00AtanDown
  have hBridge8 : (q11EdgeS005G003082P00AtanDown ^ 2) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P00AtanDown ^ 2)) = N3.frac (-4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P00AtanH2 = N3.frac (18922283401454164375890991426998880686841883747520566752687316856454180237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5bcfbc49f029e2a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P00AtanH3 = N3.frac (8935372150259461796858410825467383927091036455695) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bf2bae5eb10804fc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4686038104035749726329 : Int) * (8935372150259461796858410825467383927091036455695 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-41871494369855688575630364646606773470518064667148955644640058383493655 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH3) = N3.frac (-41871494369855688575630364646606773470518064667148955644640058383493655) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-41871494369855688575630364646606773470518064667148955644640058383493655 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18922283401454164375890991426998880686841883747520566752687316856454180237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH3)) = N3.frac (18922283401454164375890991426998880686841883747520566752687316856454180237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18922283401454164375890991426998880686841883747520566752687316856454180237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18922283401454164375890991426998880686841883747520566752687316856454180237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH3)) = q11EdgeS005G003082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P00AtanDown ^ 2) 2 3 q11EdgeS005G003082P00AtanH3 q11EdgeS005G003082P00AtanH2 q11EdgeS005G003082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_64338c14c535d42f : q11EdgeS005G003082P00AtanH1 = N3.frac (9548302218686716126077638007987829381262228340395940877187467124661082068700781060380110187810907) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P00AtanH1_exact : hsum (-q11EdgeS005G003082P00AtanDown ^ 2) 1 5 = q11EdgeS005G003082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G003082P00AtanDown = N3.frac (68454642677) (549755813888) := by simp only [q11EdgeS005G003082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68454642677 : Int) * (68454642677 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4686038104035749726329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P00AtanDown ^ 2) = (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) := pow_two q11EdgeS005G003082P00AtanDown
  have hBridge8 : (q11EdgeS005G003082P00AtanDown ^ 2) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P00AtanDown ^ 2)) = N3.frac (-4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P00AtanH1 = N3.frac (9548302218686716126077638007987829381262228340395940877187467124661082068700781060380110187810907) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64338c14c535d42f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P00AtanH2 = N3.frac (18922283401454164375890991426998880686841883747520566752687316856454180237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5bcfbc49f029e2a8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4686038104035749726329 : Int) * (18922283401454164375890991426998880686841883747520566752687316856454180237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-88670541034577409728026330394329573292942453830363612222037004380573334723593296168800790359973 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH2) = N3.frac (-88670541034577409728026330394329573292942453830363612222037004380573334723593296168800790359973) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-88670541034577409728026330394329573292942453830363612222037004380573334723593296168800790359973 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9548302218686716126077638007987829381262228340395940877187467124661082068700781060380110187810907 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH2)) = N3.frac (9548302218686716126077638007987829381262228340395940877187467124661082068700781060380110187810907) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9548302218686716126077638007987829381262228340395940877187467124661082068700781060380110187810907 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9548302218686716126077638007987829381262228340395940877187467124661082068700781060380110187810907 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH2)) = q11EdgeS005G003082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P00AtanDown ^ 2) 1 4 q11EdgeS005G003082P00AtanH2 q11EdgeS005G003082P00AtanH1 q11EdgeS005G003082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bea9ee2cbac887d0 : q11EdgeS005G003082P00AtanH0 = N3.frac (8693045186086824668318344219228803185946645141383030521623028027286260195238483101152891901519981250592548390413588245757) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P00AtanH0_exact : hsum (-q11EdgeS005G003082P00AtanDown ^ 2) 0 6 = q11EdgeS005G003082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G003082P00AtanDown = N3.frac (68454642677) (549755813888) := by simp only [q11EdgeS005G003082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (68454642677 : Int) * (68454642677 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4686038104035749726329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P00AtanDown ^ 2) = (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) := pow_two q11EdgeS005G003082P00AtanDown
  have hBridge8 : (q11EdgeS005G003082P00AtanDown ^ 2) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P00AtanDown ^ 2)) = N3.frac (-4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P00AtanH0 = N3.frac (8693045186086824668318344219228803185946645141383030521623028027286260195238483101152891901519981250592548390413588245757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bea9ee2cbac887d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P00AtanH1 = N3.frac (9548302218686716126077638007987829381262228340395940877187467124661082068700781060380110187810907) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64338c14c535d42f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4686038104035749726329 : Int) * (9548302218686716126077638007987829381262228340395940877187467124661082068700781060380110187810907 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-44743708025615041796655713379044611467837839235386931461185518039271064808738324034335783163297641912729432716851270403 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH1) = N3.frac (-44743708025615041796655713379044611467837839235386931461185518039271064808738324034335783163297641912729432716851270403) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-44743708025615041796655713379044611467837839235386931461185518039271064808738324034335783163297641912729432716851270403 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8693045186086824668318344219228803185946645141383030521623028027286260195238483101152891901519981250592548390413588245757 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH1)) = N3.frac (8693045186086824668318344219228803185946645141383030521623028027286260195238483101152891901519981250592548390413588245757) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8693045186086824668318344219228803185946645141383030521623028027286260195238483101152891901519981250592548390413588245757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8693045186086824668318344219228803185946645141383030521623028027286260195238483101152891901519981250592548390413588245757 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P00AtanDown ^ 2)) * q11EdgeS005G003082P00AtanH1)) = q11EdgeS005G003082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P00AtanDown ^ 2) 0 5 q11EdgeS005G003082P00AtanH1 q11EdgeS005G003082P00AtanH0 q11EdgeS005G003082P00AtanH1_exact hBridge33
theorem q11EdgeS005G003082P00AtanP0_exact : (q11EdgeS005G003082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G003082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e0d8f8466cf5b1c7 : q11EdgeS005G003082P00AtanP1 = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P00AtanP1_exact : (q11EdgeS005G003082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G003082P00AtanP1 = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e0d8f8466cf5b1c7
  have hBridge2 : q11EdgeS005G003082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P00AtanDown = N3.frac (68454642677) (549755813888) := by simp only [q11EdgeS005G003082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68454642677 : Int) * (68454642677 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4686038104035749726329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P00AtanDown ^ 2) = (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) := pow_two q11EdgeS005G003082P00AtanDown
  have hBridge10 : (q11EdgeS005G003082P00AtanDown ^ 2) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4686038104035749726329 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4686038104035749726329 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P00AtanP0 * (q11EdgeS005G003082P00AtanDown ^ 2)) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4686038104035749726329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4686038104035749726329 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P00AtanP0 * (q11EdgeS005G003082P00AtanDown ^ 2)) = q11EdgeS005G003082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P00AtanDown ^ 2) 0 q11EdgeS005G003082P00AtanP0 q11EdgeS005G003082P00AtanP1 q11EdgeS005G003082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f4d8f0b6b0bdcf1e : q11EdgeS005G003082P00AtanP2 = N3.frac (21958953112474963975571810123364598395816241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P00AtanP2_exact : (q11EdgeS005G003082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G003082P00AtanP2 = N3.frac (21958953112474963975571810123364598395816241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f4d8f0b6b0bdcf1e
  have hBridge2 : q11EdgeS005G003082P00AtanP1 = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e0d8f8466cf5b1c7
  have hBridge3 : q11EdgeS005G003082P00AtanDown = N3.frac (68454642677) (549755813888) := by simp only [q11EdgeS005G003082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68454642677 : Int) * (68454642677 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4686038104035749726329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P00AtanDown ^ 2) = (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) := pow_two q11EdgeS005G003082P00AtanDown
  have hBridge10 : (q11EdgeS005G003082P00AtanDown ^ 2) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4686038104035749726329 : Int) * (4686038104035749726329 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (21958953112474963975571810123364598395816241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P00AtanP1 * (q11EdgeS005G003082P00AtanDown ^ 2)) = N3.frac (21958953112474963975571810123364598395816241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21958953112474963975571810123364598395816241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (21958953112474963975571810123364598395816241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P00AtanP1 * (q11EdgeS005G003082P00AtanDown ^ 2)) = q11EdgeS005G003082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P00AtanDown ^ 2) 1 q11EdgeS005G003082P00AtanP1 q11EdgeS005G003082P00AtanP2 q11EdgeS005G003082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4d0d0b955c098ea2 : q11EdgeS005G003082P00AtanP3 = N3.frac (102900491009792105499799150144330274820649615629384487034323509289) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P00AtanP3_exact : (q11EdgeS005G003082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G003082P00AtanP3 = N3.frac (102900491009792105499799150144330274820649615629384487034323509289) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4d0d0b955c098ea2
  have hBridge2 : q11EdgeS005G003082P00AtanP2 = N3.frac (21958953112474963975571810123364598395816241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f4d8f0b6b0bdcf1e
  have hBridge3 : q11EdgeS005G003082P00AtanDown = N3.frac (68454642677) (549755813888) := by simp only [q11EdgeS005G003082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68454642677 : Int) * (68454642677 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4686038104035749726329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P00AtanDown ^ 2) = (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) := pow_two q11EdgeS005G003082P00AtanDown
  have hBridge10 : (q11EdgeS005G003082P00AtanDown ^ 2) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21958953112474963975571810123364598395816241 : Int) * (4686038104035749726329 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (102900491009792105499799150144330274820649615629384487034323509289 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P00AtanP2 * (q11EdgeS005G003082P00AtanDown ^ 2)) = N3.frac (102900491009792105499799150144330274820649615629384487034323509289) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102900491009792105499799150144330274820649615629384487034323509289 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (102900491009792105499799150144330274820649615629384487034323509289 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P00AtanP2 * (q11EdgeS005G003082P00AtanDown ^ 2)) = q11EdgeS005G003082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P00AtanDown ^ 2) 2 q11EdgeS005G003082P00AtanP2 q11EdgeS005G003082P00AtanP3 q11EdgeS005G003082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cf768596d0195c4c : q11EdgeS005G003082P00AtanP4 = N3.frac (482195621795873907883166574553951282752482453048077231626083456893447062342732639370081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P00AtanP4_exact : (q11EdgeS005G003082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G003082P00AtanP4 = N3.frac (482195621795873907883166574553951282752482453048077231626083456893447062342732639370081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cf768596d0195c4c
  have hBridge2 : q11EdgeS005G003082P00AtanP3 = N3.frac (102900491009792105499799150144330274820649615629384487034323509289) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4d0d0b955c098ea2
  have hBridge3 : q11EdgeS005G003082P00AtanDown = N3.frac (68454642677) (549755813888) := by simp only [q11EdgeS005G003082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68454642677 : Int) * (68454642677 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4686038104035749726329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P00AtanDown ^ 2) = (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) := pow_two q11EdgeS005G003082P00AtanDown
  have hBridge10 : (q11EdgeS005G003082P00AtanDown ^ 2) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102900491009792105499799150144330274820649615629384487034323509289 : Int) * (4686038104035749726329 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (482195621795873907883166574553951282752482453048077231626083456893447062342732639370081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P00AtanP3 * (q11EdgeS005G003082P00AtanDown ^ 2)) = N3.frac (482195621795873907883166574553951282752482453048077231626083456893447062342732639370081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (482195621795873907883166574553951282752482453048077231626083456893447062342732639370081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (482195621795873907883166574553951282752482453048077231626083456893447062342732639370081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P00AtanP3 * (q11EdgeS005G003082P00AtanDown ^ 2)) = q11EdgeS005G003082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P00AtanDown ^ 2) 3 q11EdgeS005G003082P00AtanP3 q11EdgeS005G003082P00AtanP4 q11EdgeS005G003082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d3711b608fd202b9 : q11EdgeS005G003082P00AtanP5 = N3.frac (2259587057334676403836149028247187475484034909178680596876504312197022829286963656564891817025920246700562649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P00AtanP5_exact : (q11EdgeS005G003082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G003082P00AtanP5 = N3.frac (2259587057334676403836149028247187475484034909178680596876504312197022829286963656564891817025920246700562649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d3711b608fd202b9
  have hBridge2 : q11EdgeS005G003082P00AtanP4 = N3.frac (482195621795873907883166574553951282752482453048077231626083456893447062342732639370081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cf768596d0195c4c
  have hBridge3 : q11EdgeS005G003082P00AtanDown = N3.frac (68454642677) (549755813888) := by simp only [q11EdgeS005G003082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68454642677 : Int) * (68454642677 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4686038104035749726329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P00AtanDown ^ 2) = (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) := pow_two q11EdgeS005G003082P00AtanDown
  have hBridge10 : (q11EdgeS005G003082P00AtanDown ^ 2) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (482195621795873907883166574553951282752482453048077231626083456893447062342732639370081 : Int) * (4686038104035749726329 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2259587057334676403836149028247187475484034909178680596876504312197022829286963656564891817025920246700562649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P00AtanP4 * (q11EdgeS005G003082P00AtanDown ^ 2)) = N3.frac (2259587057334676403836149028247187475484034909178680596876504312197022829286963656564891817025920246700562649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2259587057334676403836149028247187475484034909178680596876504312197022829286963656564891817025920246700562649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2259587057334676403836149028247187475484034909178680596876504312197022829286963656564891817025920246700562649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P00AtanP4 * (q11EdgeS005G003082P00AtanDown ^ 2)) = q11EdgeS005G003082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P00AtanDown ^ 2) 4 q11EdgeS005G003082P00AtanP4 q11EdgeS005G003082P00AtanP5 q11EdgeS005G003082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_de8b136614cef964 : q11EdgeS005G003082P00AtanP6 = N3.frac (10588511050056305927802151232587809054466849670889987266220582790775198334767830788001827040150822258392085042972102775912069285521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P00AtanP6_exact : (q11EdgeS005G003082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G003082P00AtanP6 = N3.frac (10588511050056305927802151232587809054466849670889987266220582790775198334767830788001827040150822258392085042972102775912069285521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_de8b136614cef964
  have hBridge2 : q11EdgeS005G003082P00AtanP5 = N3.frac (2259587057334676403836149028247187475484034909178680596876504312197022829286963656564891817025920246700562649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d3711b608fd202b9
  have hBridge3 : q11EdgeS005G003082P00AtanDown = N3.frac (68454642677) (549755813888) := by simp only [q11EdgeS005G003082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (68454642677 : Int) * (68454642677 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4686038104035749726329 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P00AtanDown ^ 2) = (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanDown) := pow_two q11EdgeS005G003082P00AtanDown
  have hBridge10 : (q11EdgeS005G003082P00AtanDown ^ 2) = N3.frac (4686038104035749726329) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2259587057334676403836149028247187475484034909178680596876504312197022829286963656564891817025920246700562649 : Int) * (4686038104035749726329 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (10588511050056305927802151232587809054466849670889987266220582790775198334767830788001827040150822258392085042972102775912069285521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P00AtanP5 * (q11EdgeS005G003082P00AtanDown ^ 2)) = N3.frac (10588511050056305927802151232587809054466849670889987266220582790775198334767830788001827040150822258392085042972102775912069285521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10588511050056305927802151232587809054466849670889987266220582790775198334767830788001827040150822258392085042972102775912069285521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (10588511050056305927802151232587809054466849670889987266220582790775198334767830788001827040150822258392085042972102775912069285521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P00AtanP5 * (q11EdgeS005G003082P00AtanDown ^ 2)) = q11EdgeS005G003082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P00AtanDown ^ 2) 5 q11EdgeS005G003082P00AtanP5 q11EdgeS005G003082P00AtanP6 q11EdgeS005G003082P00AtanP5_exact hBridge19
def q11EdgeS005G003082P00AtanSeries : QI := ⟨((2338071881897319958117781838887058618117512524880031172353370070114489270804857149314239418256151018122490142707249473661811799239720945249158675361323782803 : Rat) / (45045 * 2 ^ 507)), ((2338071881919508474234550456160374419351158934871183428551879737534812992367259782429739716164603184780126585568543414490348173493983405433097562377503403373 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G003082P00AtanShifted : QI := ⟨((1381229831609376781001760577152430612955779995272207292230264949387088714360281840365657093535578785050944992525928186383344431999722325449070760708318428576659314685243427 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1381229831611492842797533339632660854748658495125106171690255860247504838971470139082585028402141664901256291490316361010807836718325247978192254191411845242103799347417053 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G003082P00AtanPositive : QI := ⟨((1446086205798235786349557557323564542825735158919318456958155068301398622232717074370613939822942240309519688245749690552940846809474080074432717973946424306661449643323427 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1446086205800351848154329946264529752302619037794043459697662497775340738875294219503306666367913846070763415268537544914221493391268283328567040517166147584049732128083933 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G003082P00AtanValue : QI := ⟨((883363662357 : Rat) / 1099511627776), ((110420457795 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_19a9af826976149f : q11EdgeS005G003082P00AtanSeries.lo = N3.frac (2338071881897319958117781838887058618117512524880031172353370070114489270804857149314239418256151018122490142707249473661811799239720945249158675361323782803) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e8fcf6cc24081ce : q11EdgeS005G003082P00AtanSeries.hi = N3.frac (2338071881919508474234550456160374419351158934871183428551879737534812992367259782429739716164603184780126585568543414490348173493983405433097562377503403373) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P00AtanSeries_exact : atser q11EdgeS005G003082P00AtanRatio = q11EdgeS005G003082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G003082P00AtanRatio q11EdgeS005G003082P00AtanDown q11EdgeS005G003082P00AtanUp q11EdgeS005G003082P00AtanH0 q11EdgeS005G003082P00AtanP6 q11EdgeS005G003082P00AtanSeries
    q11EdgeS005G003082P00AtanDown_exact q11EdgeS005G003082P00AtanUp_exact q11EdgeS005G003082P00AtanH0_exact q11EdgeS005G003082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P00AtanDown = N3.frac (68454642677) (549755813888) := by simp only [q11EdgeS005G003082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P00AtanUp = N3.frac (136909285355) (1099511627776) := by simp only [q11EdgeS005G003082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P00AtanH0 = N3.frac (8693045186086824668318344219228803185946645141383030521623028027286260195238483101152891901519981250592548390413588245757) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bea9ee2cbac887d0
  have hBridge7 : q11EdgeS005G003082P00AtanP6 = N3.frac (10588511050056305927802151232587809054466849670889987266220582790775198334767830788001827040150822258392085042972102775912069285521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_de8b136614cef964
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (68454642677 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G003082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (68454642677 : Int) * (8693045186086824668318344219228803185946645141383030521623028027286260195238483101152891901519981250592548390413588245757 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (595079301988588554567281296011596274600336781140293499949089305702637147656698617488924061863757389685052494584593675608702696371489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanH0) = N3.frac (595079301988588554567281296011596274600336781140293499949089305702637147656698617488924061863757389685052494584593675608702696371489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (68454642677 : Int) * (10588511050056305927802151232587809054466849670889987266220582790775198334767830788001827040150822258392085042972102775912069285521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (724832740413070483018293222578713586849833424962649126886210067205211653840337282347064408856681069885968346181651485604380505712006744779717 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanP6) = N3.frac (724832740413070483018293222578713586849833424962649126886210067205211653840337282347064408856681069885968346181651485604380505712006744779717) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (724832740413070483018293222578713586849833424962649126886210067205211653840337282347064408856681069885968346181651485604380505712006744779717 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (724832740413070483018293222578713586849833424962649126886210067205211653840337282347064408856681069885968346181651485604380505712006744779717 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanP6) / (13 : Rat)) = N3.frac (724832740413070483018293222578713586849833424962649126886210067205211653840337282347064408856681069885968346181651485604380505712006744779717) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((595079301988588554567281296011596274600336781140293499949089305702637147656698617488924061863757389685052494584593675608702696371489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (724832740413070483018293222578713586849833424962649126886210067205211653840337282347064408856681069885968346181651485604380505712006744779717 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2338071881897319958117781838887058618117512524880031172353370070114489270804857149314239418256151018122490142707249473661811799239720945249158675361323782803 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanH0) - ((q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanP6) / (13 : Rat))) = N3.frac (2338071881897319958117781838887058618117512524880031172353370070114489270804857149314239418256151018122490142707249473661811799239720945249158675361323782803) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((595079301988588554567281296011596274600336781140293499949089305702637147656698617488924061863757389685052494584593675608702696371489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (724832740413070483018293222578713586849833424962649126886210067205211653840337282347064408856681069885968346181651485604380505712006744779717 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2338071881902343049008844417334375390149983010036900517988361228563810706570589266075352955622816174475866942521559234300850644034959302153742882102647221613 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanH0) + ((q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanP6) / (13 : Rat))) = N3.frac (2338071881902343049008844417334375390149983010036900517988361228563810706570589266075352955622816174475866942521559234300850644034959302153742882102647221613) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((136909285355 : Int) * 549755813888 - (68454642677 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G003082P00AtanUp - q11EdgeS005G003082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2338071881902343049008844417334375390149983010036900517988361228563810706570589266075352955622816174475866942521559234300850644034959302153742882102647221613 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2338071881919508474234550456160374419351158934871183428551879737534812992367259782429739716164603184780126585568543414490348173493983405433097562377503403373 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanH0) + ((q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P00AtanUp - q11EdgeS005G003082P00AtanDown)) = N3.frac (2338071881919508474234550456160374419351158934871183428551879737534812992367259782429739716164603184780126585568543414490348173493983405433097562377503403373) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G003082P00AtanSeries.lo = N3.frac (2338071881897319958117781838887058618117512524880031172353370070114489270804857149314239418256151018122490142707249473661811799239720945249158675361323782803) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19a9af826976149f
  have hBridge52 : q11EdgeS005G003082P00AtanSeries.hi = N3.frac (2338071881919508474234550456160374419351158934871183428551879737534812992367259782429739716164603184780126585568543414490348173493983405433097562377503403373) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e8fcf6cc24081ce
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2338071881897319958117781838887058618117512524880031172353370070114489270804857149314239418256151018122490142707249473661811799239720945249158675361323782803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2338071881897319958117781838887058618117512524880031172353370070114489270804857149314239418256151018122490142707249473661811799239720945249158675361323782803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanH0) - ((q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanP6) / (13 : Rat))) = q11EdgeS005G003082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2338071881919508474234550456160374419351158934871183428551879737534812992367259782429739716164603184780126585568543414490348173493983405433097562377503403373 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2338071881919508474234550456160374419351158934871183428551879737534812992367259782429739716164603184780126585568543414490348173493983405433097562377503403373 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanH0) + ((q11EdgeS005G003082P00AtanDown * q11EdgeS005G003082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P00AtanUp - q11EdgeS005G003082P00AtanDown)) = q11EdgeS005G003082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7c3c5aed1908946b : q11EdgeS005G003082P00AtanShifted.lo = N3.frac (1381229831609376781001760577152430612955779995272207292230264949387088714360281840365657093535578785050944992525928186383344431999722325449070760708318428576659314685243427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5fc9ae523b9fef6c : q11EdgeS005G003082P00AtanShifted.hi = N3.frac (1381229831611492842797533339632660854748658495125106171690255860247504838971470139082585028402141664901256291490316361010807836718325247978192254191411845242103799347417053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P00AtanShifted_exact : atanS q11EdgeS005G003082P00AtanReduced = q11EdgeS005G003082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G003082P00AtanReduced q11EdgeS005G003082P00AtanRatio q11EdgeS005G003082P00AtanIndex q11EdgeS005G003082P00AtanSeries q11EdgeS005G003082P00AtanShifted
    q11EdgeS005G003082P00AtanIndex_exact q11EdgeS005G003082P00AtanRatio_exact q11EdgeS005G003082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P00AtanSeries.lo = N3.frac (2338071881897319958117781838887058618117512524880031172353370070114489270804857149314239418256151018122490142707249473661811799239720945249158675361323782803) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19a9af826976149f
  have hBridge9 : q11EdgeS005G003082P00AtanSeries.hi = N3.frac (2338071881919508474234550456160374419351158934871183428551879737534812992367259782429739716164603184780126585568543414490348173493983405433097562377503403373) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e8fcf6cc24081ce
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2338071881897319958117781838887058618117512524880031172353370070114489270804857149314239418256151018122490142707249473661811799239720945249158675361323782803 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1381229831609376781001760577152430612955779995272207292230264949387088714360281840365657093535578785050944992525928186383344431999722325449070760708318428576659314685243427 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G003082P00AtanSeries.lo) = N3.frac (1381229831609376781001760577152430612955779995272207292230264949387088714360281840365657093535578785050944992525928186383344431999722325449070760708318428576659314685243427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2338071881919508474234550456160374419351158934871183428551879737534812992367259782429739716164603184780126585568543414490348173493983405433097562377503403373 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1381229831611492842797533339632660854748658495125106171690255860247504838971470139082585028402141664901256291490316361010807836718325247978192254191411845242103799347417053 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G003082P00AtanSeries.hi) = N3.frac (1381229831611492842797533339632660854748658495125106171690255860247504838971470139082585028402141664901256291490316361010807836718325247978192254191411845242103799347417053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G003082P00AtanShifted.lo = N3.frac (1381229831609376781001760577152430612955779995272207292230264949387088714360281840365657093535578785050944992525928186383344431999722325449070760708318428576659314685243427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c3c5aed1908946b
  have hBridge21 : q11EdgeS005G003082P00AtanShifted.hi = N3.frac (1381229831611492842797533339632660854748658495125106171690255860247504838971470139082585028402141664901256291490316361010807836718325247978192254191411845242103799347417053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5fc9ae523b9fef6c
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1381229831609376781001760577152430612955779995272207292230264949387088714360281840365657093535578785050944992525928186383344431999722325449070760708318428576659314685243427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1381229831609376781001760577152430612955779995272207292230264949387088714360281840365657093535578785050944992525928186383344431999722325449070760708318428576659314685243427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G003082P00AtanSeries.lo) = q11EdgeS005G003082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1381229831611492842797533339632660854748658495125106171690255860247504838971470139082585028402141664901256291490316361010807836718325247978192254191411845242103799347417053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1381229831611492842797533339632660854748658495125106171690255860247504838971470139082585028402141664901256291490316361010807836718325247978192254191411845242103799347417053 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G003082P00AtanSeries.hi) = q11EdgeS005G003082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G003082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_224d6b2b607fec05 : q11EdgeS005G003082P00AtanPositive.lo = N3.frac (1446086205798235786349557557323564542825735158919318456958155068301398622232717074370613939822942240309519688245749690552940846809474080074432717973946424306661449643323427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7e8bce9ce859bb3 : q11EdgeS005G003082P00AtanPositive.hi = N3.frac (1446086205800351848154329946264529752302619037794043459697662497775340738875294219503306666367913846070763415268537544914221493391268283328567040517166147584049732128083933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G003082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P00AtanPositive_exact : atanP q11EdgeS005G003082P00AtanMagnitude = q11EdgeS005G003082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082P00AtanMagnitude q11EdgeS005G003082P00AtanReduced q11EdgeS005G003082P00AtanShifted q11EdgeS005G003082P00AtanPositive
    q11EdgeS005G003082P00AtanReduced_exact q11EdgeS005G003082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P00AtanMagnitude = N3.frac (9500253771692241786399) (9163955391050000000000) := by simp only [q11EdgeS005G003082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9163955391050000000000 < (9500253771692241786399 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G003082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G003082P00AtanShifted.lo = N3.frac (1381229831609376781001760577152430612955779995272207292230264949387088714360281840365657093535578785050944992525928186383344431999722325449070760708318428576659314685243427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c3c5aed1908946b
  have hBridge24 : q11EdgeS005G003082P00AtanShifted.hi = N3.frac (1381229831611492842797533339632660854748658495125106171690255860247504838971470139082585028402141664901256291490316361010807836718325247978192254191411845242103799347417053) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5fc9ae523b9fef6c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1381229831611492842797533339632660854748658495125106171690255860247504838971470139082585028402141664901256291490316361010807836718325247978192254191411845242103799347417053 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1446086205798235786349557557323564542825735158919318456958155068301398622232717074370613939822942240309519688245749690552940846809474080074432717973946424306661449643323427 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G003082P00AtanShifted.hi) = N3.frac (1446086205798235786349557557323564542825735158919318456958155068301398622232717074370613939822942240309519688245749690552940846809474080074432717973946424306661449643323427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1381229831609376781001760577152430612955779995272207292230264949387088714360281840365657093535578785050944992525928186383344431999722325449070760708318428576659314685243427 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1446086205800351848154329946264529752302619037794043459697662497775340738875294219503306666367913846070763415268537544914221493391268283328567040517166147584049732128083933 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G003082P00AtanShifted.lo) = N3.frac (1446086205800351848154329946264529752302619037794043459697662497775340738875294219503306666367913846070763415268537544914221493391268283328567040517166147584049732128083933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G003082P00AtanPositive.lo = N3.frac (1446086205798235786349557557323564542825735158919318456958155068301398622232717074370613939822942240309519688245749690552940846809474080074432717973946424306661449643323427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_224d6b2b607fec05
  have hBridge46 : q11EdgeS005G003082P00AtanPositive.hi = N3.frac (1446086205800351848154329946264529752302619037794043459697662497775340738875294219503306666367913846070763415268537544914221493391268283328567040517166147584049732128083933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b7e8bce9ce859bb3
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1446086205798235786349557557323564542825735158919318456958155068301398622232717074370613939822942240309519688245749690552940846809474080074432717973946424306661449643323427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1446086205798235786349557557323564542825735158919318456958155068301398622232717074370613939822942240309519688245749690552940846809474080074432717973946424306661449643323427 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G003082P00AtanShifted.hi) = q11EdgeS005G003082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1446086205800351848154329946264529752302619037794043459697662497775340738875294219503306666367913846070763415268537544914221493391268283328567040517166147584049732128083933 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1446086205800351848154329946264529752302619037794043459697662497775340738875294219503306666367913846070763415268537544914221493391268283328567040517166147584049732128083933 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G003082P00AtanShifted.lo) = q11EdgeS005G003082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G003082P00AtanValue_exact : atanI q11EdgeS005G003082P00AtanArgument = q11EdgeS005G003082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G003082P00AtanArgument q11EdgeS005G003082P00AtanMagnitude q11EdgeS005G003082P00AtanPositive q11EdgeS005G003082P00AtanValue
    q11EdgeS005G003082P00AtanMagnitude_exact q11EdgeS005G003082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P00AtanArgument = N3.frac (9500253771692241786399) (9163955391050000000000) := by simp only [q11EdgeS005G003082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9163955391050000000000 ≤ (9500253771692241786399 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G003082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P00AtanPositive.lo = N3.frac (1446086205798235786349557557323564542825735158919318456958155068301398622232717074370613939822942240309519688245749690552940846809474080074432717973946424306661449643323427) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_224d6b2b607fec05
  have hBridge10 : q11EdgeS005G003082P00AtanPositive.hi = N3.frac (1446086205800351848154329946264529752302619037794043459697662497775340738875294219503306666367913846070763415268537544914221493391268283328567040517166147584049732128083933) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b7e8bce9ce859bb3
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (883363662357 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1446086205798235786349557557323564542825735158919318456958155068301398622232717074370613939822942240309519688245749690552940846809474080074432717973946424306661449643323427 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1676576622850610068590380755103830742677842050731778467619442881680637399008056790726178644214219295582677597985301106770228775804156336944075224416870697478395831204708352 rfl
  have hInt13 : (1446086205798235786349557557323564542825735158919318456958155068301398622232717074370613939822942240309519688245749690552940846809474080074432717973946424306661449643323427 : Int) * 1099511627776 < ((883363662357 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 123348669296383468210695049261393913225461671973419938658326401472320936673688391460306967465716651180770774652955038232337036221104985444684340100505302521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS005G003082P00AtanPositive.lo) = N3.frac (883363662357) 1099511627776 := root129_rdn_cert (883363662357 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((883363662360 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1446086205800351848154329946264529752302619037794043459697662497775340738875294219503306666367913846070763415268537544914221493391268283328567040517166147584049732128083933 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 403360597996532684649067386886796536552941551803254740403520360657577560146541703850582139099977315150252847002893327879411898347858873413086148131586746286329696782123007 rfl
  have hInt17 : (1446086205800351848154329946264529752302619037794043459697662497775340738875294219503306666367913846070763415268537544914221493391268283328567040517166147584049732128083933 : Int) * 1099511627776 ≤ (883363662360 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1396564694150460852152008417478428119350362170901943665874248922495380775535203478335903472579958631613195525635362817123153913677402448975673416385789253713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS005G003082P00AtanPositive.hi) = N3.frac (883363662360) 1099511627776 := root129_rup_cert (883363662360 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G003082P00AtanValue.lo = N3.frac (883363662357) (1099511627776) := by simp only [q11EdgeS005G003082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G003082P00AtanValue.hi = N3.frac (110420457795) (137438953472) := by simp only [q11EdgeS005G003082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (883363662357 : Int) * 1099511627776 = (883363662357 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G003082P00AtanPositive.lo) = q11EdgeS005G003082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (883363662360 : Int) * 137438953472 = (110420457795 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G003082P00AtanPositive.hi) = q11EdgeS005G003082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G003082P00 : EV := ⟨⟨((319248515077 : Rat) / 1099511627776), ((319248515089 : Rat) / 1099511627776)⟩, ⟨((523065456889 : Rat) / 1099511627776), ((1046130913791 : Rat) / 2199023255552)⟩, ⟨((883363662357 : Rat) / 1099511627776), ((110420457795 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G003082P00AtU_exact : edge q11EdgeS005G003082P00U q11EdgeS005G003082Y = q11EdgeS005G003082P00 := by
  refine q11Edge082_exact q11EdgeS005G003082P00U q11EdgeS005G003082Y q11EdgeS005G003082P00LogArgument q11EdgeS005G003082P00AtanArgument q11EdgeS005G003082P00LogValue q11EdgeS005G003082P00AtanValue q11EdgeS005G003082P00
    q11EdgeS005G003082P00LogArgument_exact q11EdgeS005G003082P00AtanArgument_exact q11EdgeS005G003082P00LogValue_exact q11EdgeS005G003082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P00U = N3.frac (9500253771692241786399) (8202764188675058005000) := by simp only [q11EdgeS005G003082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (8202764188675058005000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 8202764188675058005000 ≤ (9500253771692241786399 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G003082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1640552837735011601 ≤ (1832791078210000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G003082P00LogValue.lo = N3.frac (523065456889) (549755813888) := by simp only [q11EdgeS005G003082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G003082P00LogValue.hi = N3.frac (1046130913791) (1099511627776) := by simp only [q11EdgeS005G003082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (523065456889 : Int) * (1099511627776 : Int) = (523065456889 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P00LogValue.lo) = N3.frac (523065456889) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1046130913791 : Int) * (2199023255552 : Int) = (1046130913791 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P00LogValue.hi) = N3.frac (1046130913791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G003082P00AtanValue.lo = N3.frac (883363662357) (1099511627776) := by simp only [q11EdgeS005G003082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G003082P00AtanValue.hi = N3.frac (110420457795) (137438953472) := by simp only [q11EdgeS005G003082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((523065456889 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-576446170887 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P00LogValue.lo) - (1 : Rat)) = N3.frac (-576446170887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (9019034605352793011808769146880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (9500253771692241786399 : Int) * (-576446170887 : Int) * (9019034605352793011808769146880000 : Int) = (-5476384909146772291974680106365913 : Int) * 8202764188675058005000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5476384909146772291974680106365913) (9019034605352793011808769146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1832791078210000000 : Int) * (883363662357 : Int) * (14092241570863739080951201792 : Int) = (12648601868615784530788828125 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G003082Y * q11EdgeS005G003082P00AtanValue.lo) = N3.frac (12648601868615784530788828125) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9019034605352793011808769146880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9019034605352793011808769146880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-5476384909146772291974680106365913 : Int) * 14092241570863739080951201792 + (12648601868615784530788828125 : Int) * 9019034605352793011808769146880000) * (9019034605352793011808769146880000 : Int) = (2618720286767329807730169893634087 : Int) * 9019034605352793011808769146880000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P00AtanValue.lo)) = N3.frac (2618720286767329807730169893634087) (9019034605352793011808769146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1046130913791 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1152892341761 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P00LogValue.hi) - (1 : Rat)) = N3.frac (-1152892341761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (9500253771692241786399 : Int) * (-1152892341761 : Int) * (18038069210705586023617538293760000 : Int) = (-10952769818170041284917361069508639 : Int) * 8202764188675058005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P00LogValue.hi) - (1 : Rat))) = N3.frac (-10952769818170041284917361069508639) (18038069210705586023617538293760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1761530196357967385118900224 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1832791078210000000 : Int) * (110420457795 : Int) * (1761530196357967385118900224 : Int) = (1581075233582342571460546875 : Int) * 1640552837735011601 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G003082Y * q11EdgeS005G003082P00AtanValue.hi) = N3.frac (1581075233582342571460546875) (1761530196357967385118900224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1761530196357967385118900224 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (18038069210705586023617538293760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-10952769818170041284917361069508639 : Int) * 1761530196357967385118900224 + (1581075233582342571460546875 : Int) * 18038069210705586023617538293760000) * (18038069210705586023617538293760000 : Int) = (5237440573713146646838638930491361 : Int) * 18038069210705586023617538293760000 * 1761530196357967385118900224 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P00AtanValue.hi)) = N3.frac (5237440573713146646838638930491361) (18038069210705586023617538293760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9019034605352793011808769146880000 : Nat) := by decide +kernel
  have hInt79 : (319248515077 : Int) * 9019034605352793011808769146880000 ≤ (2618720286767329807730169893634087 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (2618720286767329807730169893634087 : Int) * 1099511627776 < ((319248515077 : Int)+1) * 9019034605352793011808769146880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P00AtanValue.lo))) = N3.frac (319248515077) 1099511627776 := root129_rdn_cert (319248515077 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (18038069210705586023617538293760000 : Nat) := by decide +kernel
  have hInt83 : ((319248515089 : Int)-1) * 18038069210705586023617538293760000 < (5237440573713146646838638930491361 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5237440573713146646838638930491361 : Int) * 1099511627776 ≤ (319248515089 : Int) * 18038069210705586023617538293760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P00AtanValue.hi))) = N3.frac (319248515089) 1099511627776 := root129_rup_cert (319248515089 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G003082P00.g.lo = N3.frac (319248515077) (1099511627776) := by simp only [q11EdgeS005G003082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (319248515077 : Int) * 1099511627776 = (319248515077 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P00AtanValue.lo))) = q11EdgeS005G003082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G003082P00.g.hi = N3.frac (319248515089) (1099511627776) := by simp only [q11EdgeS005G003082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (319248515089 : Int) * 1099511627776 = (319248515089 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G003082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P00AtanValue.hi))) = q11EdgeS005G003082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G003082P00.l.lo = N3.frac (523065456889) (1099511627776) := by simp only [q11EdgeS005G003082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (523065456889 : Int) * 1099511627776 = (523065456889 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P00LogValue.lo) = q11EdgeS005G003082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G003082P00.l.hi = N3.frac (1046130913791) (2199023255552) := by simp only [q11EdgeS005G003082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1046130913791 : Int) * 2199023255552 = (1046130913791 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P00LogValue.hi) = q11EdgeS005G003082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G003082P00.a.lo = N3.frac (883363662357) (1099511627776) := by simp only [q11EdgeS005G003082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (883363662357 : Int) * 1099511627776 = (883363662357 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G003082P00AtanValue.lo = q11EdgeS005G003082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G003082P00.a.hi = N3.frac (110420457795) (137438953472) := by simp only [q11EdgeS005G003082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (110420457795 : Int) * 137438953472 = (110420457795 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G003082P00AtanValue.hi = q11EdgeS005G003082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G003082P00_exact : edge (q11EdgeS005G003082X - pinnedEdge 0) q11EdgeS005G003082Y = q11EdgeS005G003082P00 := by
  rw [q11EdgeS005G003082P00U_exact]
  exact q11EdgeS005G003082P00AtU_exact

end Li2Lean.P0.Q11Data
end
