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

def q11EdgeS005G003082P06U : Rat := ((3348180630185948282649 : Rat) / 8202764188675058005000)
def q11EdgeS005G003082P06LogArgument : Rat := ((95188391941506732196431370541560112394457201 : Rat) / 67285340335009982600929153190114580025000000)
def q11EdgeS005G003082P06AtanArgument : Rat := ((3348180630185948282649 : Rat) / 9163955391050000000000)
theorem q11EdgeS005G003082P06U_exact : q11EdgeS005G003082X - pinnedEdge 6 = q11EdgeS005G003082P06U := by
  have hBridge1 : q11EdgeS005G003082X = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11550944818861006287649 : Int) * 32 - (32 : Int) * 8202764188675058005000) * (8202764188675058005000 : Int) = (3348180630185948282649 : Int) * 8202764188675058005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082X - pinnedEdge 6) = N3.frac (3348180630185948282649) (8202764188675058005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G003082P06U = N3.frac (3348180630185948282649) (8202764188675058005000) := by simp only [q11EdgeS005G003082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3348180630185948282649 : Int) * 8202764188675058005000 = (3348180630185948282649 : Int) * 8202764188675058005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G003082X - pinnedEdge 6) = q11EdgeS005G003082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G003082P06LogArgument_exact : q11EdgeS005G003082P06U ^ 2 + q11EdgeS005G003082Y ^ 2 = q11EdgeS005G003082P06LogArgument := by
  have hBridge1 : q11EdgeS005G003082P06U = N3.frac (3348180630185948282649) (8202764188675058005000) := by simp only [q11EdgeS005G003082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3348180630185948282649 : Int) * (3348180630185948282649 : Int) * (67285340335009982600929153190114580025000000 : Int) = (11210313532352373776328870541560112394457201 : Int) * 8202764188675058005000 * 8202764188675058005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P06U * q11EdgeS005G003082P06U) = N3.frac (11210313532352373776328870541560112394457201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P06U ^ 2) = (q11EdgeS005G003082P06U * q11EdgeS005G003082P06U) := pow_two q11EdgeS005G003082P06U
  have hBridge8 : (q11EdgeS005G003082P06U ^ 2) = N3.frac (11210313532352373776328870541560112394457201) (67285340335009982600929153190114580025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((11210313532352373776328870541560112394457201 : Int) * 2691413613400399304037166127604583201 + (3359123136366174336804100000000000000 : Int) * 67285340335009982600929153190114580025000000) * (67285340335009982600929153190114580025000000 : Int) = (95188391941506732196431370541560112394457201 : Int) * 67285340335009982600929153190114580025000000 * 2691413613400399304037166127604583201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G003082P06U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = N3.frac (95188391941506732196431370541560112394457201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082P06LogArgument = N3.frac (95188391941506732196431370541560112394457201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (95188391941506732196431370541560112394457201 : Int) * 67285340335009982600929153190114580025000000 = (95188391941506732196431370541560112394457201 : Int) * 67285340335009982600929153190114580025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G003082P06U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = q11EdgeS005G003082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G003082P06AtanArgument_exact : q11EdgeS005G003082P06U / q11EdgeS005G003082Y = q11EdgeS005G003082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G003082P06U = N3.frac (3348180630185948282649) (8202764188675058005000) := by simp only [q11EdgeS005G003082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1832791078210000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (3348180630185948282649 : Int) * 1640552837735011601 * (9163955391050000000000 : Int) = (3348180630185948282649 : Int) * 8202764188675058005000 * (1832791078210000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P06U / q11EdgeS005G003082Y) = N3.frac (3348180630185948282649) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G003082P06AtanArgument = N3.frac (3348180630185948282649) (9163955391050000000000) := by simp only [q11EdgeS005G003082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3348180630185948282649 : Int) * 9163955391050000000000 = (3348180630185948282649 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P06U / q11EdgeS005G003082Y) = q11EdgeS005G003082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G003082P06LogK : Int := 1
def q11EdgeS005G003082P06LogDown : Rat := ((24304315223 : Rat) / 34359738368)
def q11EdgeS005G003082P06LogUp : Rat := ((777738087137 : Rat) / 1099511627776)
def q11EdgeS005G003082P06LogY : Rat := ((-10055423145 : Rat) / 58664053591)
theorem q11EdgeS005G003082P06LogK_exact : logRed q11EdgeS005G003082P06LogArgument = q11EdgeS005G003082P06LogK := by
  have hBridge1 : q11EdgeS005G003082P06LogArgument = N3.frac (95188391941506732196431370541560112394457201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (67285340335009982600929153190114580025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-13978164693434205617230299079616499335617199 : Int) * 95188391941506732196431370541560112394457201 + (19774872399199688985663191047748027596093917 : Int) * 67285340335009982600929153190114580025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G003082P06LogArgument.num = (95188391941506732196431370541560112394457201 : Int) ∧ q11EdgeS005G003082P06LogArgument.den = (67285340335009982600929153190114580025000000 : Nat) := N3.canonical hInt2 (-13978164693434205617230299079616499335617199) (19774872399199688985663191047748027596093917) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 95188391941506732196431370541560112394457201 := by decide +kernel
  have hInt6 : (95188391941506732196431370541560112394457201 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 95188391941506732196431370541560112394457201 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (95188391941506732196431370541560112394457201 : Int) * 1 * (134570680670019965201858306380229160050000000 : Int) = (95188391941506732196431370541560112394457201 : Int) * 67285340335009982600929153190114580025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P06LogArgument / pow2z (1 : Int)) = N3.frac (95188391941506732196431370541560112394457201) (134570680670019965201858306380229160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (95188391941506732196431370541560112394457201 : Int) * 3 ≤ (4 : Int) * 134570680670019965201858306380229160050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G003082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (134570680670019965201858306380229160050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 134570680670019965201858306380229160050000000 ≤ (95188391941506732196431370541560112394457201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G003082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 145 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G003082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G003082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 95188391941506732196431370541560112394457201 : Int) - (Nat.log2 67285340335009982600929153190114580025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G003082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G003082P06LogDown_exact : rdn (q11EdgeS005G003082P06LogArgument / pow2z q11EdgeS005G003082P06LogK) = q11EdgeS005G003082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G003082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P06LogArgument = N3.frac (95188391941506732196431370541560112394457201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (134570680670019965201858306380229160050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (95188391941506732196431370541560112394457201 : Int) * 1 * (134570680670019965201858306380229160050000000 : Int) = (95188391941506732196431370541560112394457201 : Int) * 67285340335009982600929153190114580025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P06LogArgument / pow2z q11EdgeS005G003082P06LogK) = N3.frac (95188391941506732196431370541560112394457201) (134570680670019965201858306380229160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (134570680670019965201858306380229160050000000 : Nat) := by decide +kernel
  have hInt17 : (777738087136 : Int) * 134570680670019965201858306380229160050000000 ≤ (95188391941506732196431370541560112394457201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (95188391941506732196431370541560112394457201 : Int) * 1099511627776 < ((777738087136 : Int)+1) * 134570680670019965201858306380229160050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G003082P06LogArgument / pow2z q11EdgeS005G003082P06LogK)) = N3.frac (777738087136) 1099511627776 := root129_rdn_cert (777738087136 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P06LogDown = N3.frac (24304315223) (34359738368) := by simp only [q11EdgeS005G003082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (777738087136 : Int) * 34359738368 = (24304315223 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G003082P06LogArgument / pow2z q11EdgeS005G003082P06LogK)) = q11EdgeS005G003082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P06LogUp_exact : rup (q11EdgeS005G003082P06LogArgument / pow2z q11EdgeS005G003082P06LogK) = q11EdgeS005G003082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G003082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P06LogArgument = N3.frac (95188391941506732196431370541560112394457201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (134570680670019965201858306380229160050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (95188391941506732196431370541560112394457201 : Int) * 1 * (134570680670019965201858306380229160050000000 : Int) = (95188391941506732196431370541560112394457201 : Int) * 67285340335009982600929153190114580025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P06LogArgument / pow2z q11EdgeS005G003082P06LogK) = N3.frac (95188391941506732196431370541560112394457201) (134570680670019965201858306380229160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (134570680670019965201858306380229160050000000 : Nat) := by decide +kernel
  have hInt17 : ((777738087137 : Int)-1) * 134570680670019965201858306380229160050000000 < (95188391941506732196431370541560112394457201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (95188391941506732196431370541560112394457201 : Int) * 1099511627776 ≤ (777738087137 : Int) * 134570680670019965201858306380229160050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G003082P06LogArgument / pow2z q11EdgeS005G003082P06LogK)) = N3.frac (777738087137) 1099511627776 := root129_rup_cert (777738087137 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P06LogUp = N3.frac (777738087137) (1099511627776) := by simp only [q11EdgeS005G003082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (777738087137 : Int) * 1099511627776 = (777738087137 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G003082P06LogArgument / pow2z q11EdgeS005G003082P06LogK)) = q11EdgeS005G003082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P06LogY_exact : logCoordinate q11EdgeS005G003082P06LogDown = q11EdgeS005G003082P06LogY := by
  have hBridge1 : q11EdgeS005G003082P06LogDown = N3.frac (24304315223) (34359738368) := by simp only [q11EdgeS005G003082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((24304315223 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-10055423145 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082P06LogDown - (1 : Rat)) = N3.frac (-10055423145) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((24304315223 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (58664053591 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P06LogDown + (1 : Rat)) = N3.frac (58664053591) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-10055423145 : Int) * 34359738368 * (58664053591 : Int) = (-10055423145 : Int) * 34359738368 * (58664053591 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G003082P06LogDown - (1 : Rat)) / (q11EdgeS005G003082P06LogDown + (1 : Rat))) = N3.frac (-10055423145) (58664053591) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G003082P06LogDown = ((q11EdgeS005G003082P06LogDown - (1 : Rat)) / (q11EdgeS005G003082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G003082P06LogDown = N3.frac (-10055423145) (58664053591) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G003082P06LogY = N3.frac (-10055423145) (58664053591) := by simp only [q11EdgeS005G003082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-10055423145 : Int) * 58664053591 = (-10055423145 : Int) * 58664053591 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G003082P06LogDown = q11EdgeS005G003082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G003082P06LogH0 : Rat := ((37542206625817556116702127507248677009771722864811638901178150849322556747121471672874584049404675890224789852 : Rat) / 37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877)
def q11EdgeS005G003082P06LogH1 : Rat := ((10995575167977362218103263413746669201367643246604153320746252472950944775739297614090797 : Rat) / 32403246880406444431437656312153622393933471112993377541026063416403098048120814628509351)
def q11EdgeS005G003082P06LogH2 : Rat := ((3205913074604109159297453292915712672758664785947851980320976488032 : Rat) / 15692536297469936307775368808443603551646293537702890109794017620785)
def q11EdgeS005G003082P06LogH3 : Rat := ((133329625269982930839591478235985377970933271 : Rat) / 911966740948977119223855835211088956994709997)
def q11EdgeS005G003082P06LogH4 : Rat := ((38766186832629935167316 : Rat) / 340705647189044279532819)
def q11EdgeS005G003082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P06LogP1 : Rat := ((101111534625001691025 : Rat) / 3441471183727719995281)
def q11EdgeS005G003082P06LogP2 : Rat := ((10223542434222915854890678484109565550625 : Rat) / 11843723908428274275634491366377778662268961)
def q11EdgeS005G003082P06LogP3 : Rat := ((1033718064828104429696085144942070365975310469268710245640625 : Rat) / 40759834538882951448767191710243126108172191007020493791672773041)
def q11EdgeS005G003082P06LogP4 : Rat := ((104520819904356623759422167305051518250881252073128817830570605114883759437890625 : Rat) / 140273796019075517019210633385946417289755286203434534809636638166247177697492704019521)
def q11EdgeS005G003082P06LogP5 : Rat := ((10568260500792920698918390904116952301903266180499167692630344085239943285911962862959694083994140625 : Rat) / 482748226831748556299489044036114909598751726432857000859983065027798829860667532883428749977960751851880401)
def q11EdgeS005G003082P06LogP6 : Rat := ((1068573037551961112396279435299631166195344186179399419907767271905449907214130450594958297630181544518495026816650390625 : Rat) / 1661364111637115583358455839645750202609426902496954100782647235790359455910376900162047240200302494860321611595638000426696387681)
theorem q11EdgeS005G003082P06LogH6_exact : hsum (q11EdgeS005G003082P06LogY ^ 2) 6 0 = q11EdgeS005G003082P06LogH6 := by
  have hBridge1 : q11EdgeS005G003082P06LogY = N3.frac (-10055423145) (58664053591) := by simp only [q11EdgeS005G003082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10055423145 : Int) * (-10055423145 : Int) * (3441471183727719995281 : Int) = (101111534625001691025 : Int) * 58664053591 * 58664053591 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) = N3.frac (101111534625001691025) (3441471183727719995281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P06LogY ^ 2) = (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) := pow_two q11EdgeS005G003082P06LogY
  have hBridge8 : (q11EdgeS005G003082P06LogY ^ 2) = N3.frac (101111534625001691025) (3441471183727719995281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G003082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G003082P06LogH5_exact : hsum (q11EdgeS005G003082P06LogY ^ 2) 5 1 = q11EdgeS005G003082P06LogH5 := by
  have hBridge1 : q11EdgeS005G003082P06LogY = N3.frac (-10055423145) (58664053591) := by simp only [q11EdgeS005G003082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10055423145 : Int) * (-10055423145 : Int) * (3441471183727719995281 : Int) = (101111534625001691025 : Int) * 58664053591 * 58664053591 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) = N3.frac (101111534625001691025) (3441471183727719995281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P06LogY ^ 2) = (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) := pow_two q11EdgeS005G003082P06LogY
  have hBridge8 : (q11EdgeS005G003082P06LogY ^ 2) = N3.frac (101111534625001691025) (3441471183727719995281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (101111534625001691025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3441471183727719995281 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH6)) = q11EdgeS005G003082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P06LogY ^ 2) 5 0 q11EdgeS005G003082P06LogH6 q11EdgeS005G003082P06LogH5 q11EdgeS005G003082P06LogH6_exact hBridge32
theorem q11EdgeS005G003082P06LogH4_exact : hsum (q11EdgeS005G003082P06LogY ^ 2) 4 2 = q11EdgeS005G003082P06LogH4 := by
  have hBridge1 : q11EdgeS005G003082P06LogY = N3.frac (-10055423145) (58664053591) := by simp only [q11EdgeS005G003082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10055423145 : Int) * (-10055423145 : Int) * (3441471183727719995281 : Int) = (101111534625001691025 : Int) * 58664053591 * 58664053591 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) = N3.frac (101111534625001691025) (3441471183727719995281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P06LogY ^ 2) = (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) := pow_two q11EdgeS005G003082P06LogY
  have hBridge8 : (q11EdgeS005G003082P06LogY ^ 2) = N3.frac (101111534625001691025) (3441471183727719995281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P06LogH4 = N3.frac (38766186832629935167316) (340705647189044279532819) := by simp only [q11EdgeS005G003082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37856183021004919948091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (101111534625001691025 : Int) * (1 : Int) * (37856183021004919948091 : Int) = (101111534625001691025 : Int) * 3441471183727719995281 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH5) = N3.frac (101111534625001691025) (37856183021004919948091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37856183021004919948091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (340705647189044279532819 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37856183021004919948091 + (101111534625001691025 : Int) * 9) * (340705647189044279532819 : Int) = (38766186832629935167316 : Int) * 9 * 37856183021004919948091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH5)) = N3.frac (38766186832629935167316) (340705647189044279532819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340705647189044279532819 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (340705647189044279532819 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38766186832629935167316 : Int) * 340705647189044279532819 = (38766186832629935167316 : Int) * 340705647189044279532819 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH5)) = q11EdgeS005G003082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P06LogY ^ 2) 4 1 q11EdgeS005G003082P06LogH5 q11EdgeS005G003082P06LogH4 q11EdgeS005G003082P06LogH5_exact hBridge32
theorem q11EdgeS005G003082P06LogH3_exact : hsum (q11EdgeS005G003082P06LogY ^ 2) 3 3 = q11EdgeS005G003082P06LogH3 := by
  have hBridge1 : q11EdgeS005G003082P06LogY = N3.frac (-10055423145) (58664053591) := by simp only [q11EdgeS005G003082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10055423145 : Int) * (-10055423145 : Int) * (3441471183727719995281 : Int) = (101111534625001691025 : Int) * 58664053591 * 58664053591 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) = N3.frac (101111534625001691025) (3441471183727719995281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P06LogY ^ 2) = (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) := pow_two q11EdgeS005G003082P06LogY
  have hBridge8 : (q11EdgeS005G003082P06LogY ^ 2) = N3.frac (101111534625001691025) (3441471183727719995281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P06LogH3 = N3.frac (133329625269982930839591478235985377970933271) (911966740948977119223855835211088956994709997) := by simp only [q11EdgeS005G003082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P06LogH4 = N3.frac (38766186832629935167316) (340705647189044279532819) := by simp only [q11EdgeS005G003082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (340705647189044279532819 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (130280962992711017031979405030155565284958571 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (101111534625001691025 : Int) * (38766186832629935167316 : Int) * (130280962992711017031979405030155565284958571 : Int) = (435523182467416258230296172261401812282100 : Int) * 3441471183727719995281 * 340705647189044279532819 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH4) = N3.frac (435523182467416258230296172261401812282100) (130280962992711017031979405030155565284958571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (130280962992711017031979405030155565284958571 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (911966740948977119223855835211088956994709997 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 130280962992711017031979405030155565284958571 + (435523182467416258230296172261401812282100 : Int) * 7) * (911966740948977119223855835211088956994709997 : Int) = (133329625269982930839591478235985377970933271 : Int) * 7 * 130280962992711017031979405030155565284958571 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH4)) = N3.frac (133329625269982930839591478235985377970933271) (911966740948977119223855835211088956994709997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (911966740948977119223855835211088956994709997 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (911966740948977119223855835211088956994709997 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (133329625269982930839591478235985377970933271 : Int) * 911966740948977119223855835211088956994709997 = (133329625269982930839591478235985377970933271 : Int) * 911966740948977119223855835211088956994709997 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH4)) = q11EdgeS005G003082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P06LogY ^ 2) 3 2 q11EdgeS005G003082P06LogH4 q11EdgeS005G003082P06LogH3 q11EdgeS005G003082P06LogH4_exact hBridge32
theorem q11EdgeS005G003082P06LogH2_exact : hsum (q11EdgeS005G003082P06LogY ^ 2) 2 4 = q11EdgeS005G003082P06LogH2 := by
  have hBridge1 : q11EdgeS005G003082P06LogY = N3.frac (-10055423145) (58664053591) := by simp only [q11EdgeS005G003082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10055423145 : Int) * (-10055423145 : Int) * (3441471183727719995281 : Int) = (101111534625001691025 : Int) * 58664053591 * 58664053591 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) = N3.frac (101111534625001691025) (3441471183727719995281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P06LogY ^ 2) = (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) := pow_two q11EdgeS005G003082P06LogY
  have hBridge8 : (q11EdgeS005G003082P06LogY ^ 2) = N3.frac (101111534625001691025) (3441471183727719995281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P06LogH2 = N3.frac (3205913074604109159297453292915712672758664785947851980320976488032) (15692536297469936307775368808443603551646293537702890109794017620785) := by simp only [q11EdgeS005G003082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P06LogH3 = N3.frac (133329625269982930839591478235985377970933271) (911966740948977119223855835211088956994709997) := by simp only [q11EdgeS005G003082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (911966740948977119223855835211088956994709997 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3138507259493987261555073761688720710329258707540578021958803524157 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (101111534625001691025 : Int) * (133329625269982930839591478235985377970933271 : Int) * (3138507259493987261555073761688720710329258707540578021958803524157 : Int) = (13481163022024379548475906245398392485881215681454791672434592775 : Int) * 3441471183727719995281 * 911966740948977119223855835211088956994709997 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH3) = N3.frac (13481163022024379548475906245398392485881215681454791672434592775) (3138507259493987261555073761688720710329258707540578021958803524157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3138507259493987261555073761688720710329258707540578021958803524157 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15692536297469936307775368808443603551646293537702890109794017620785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3138507259493987261555073761688720710329258707540578021958803524157 + (13481163022024379548475906245398392485881215681454791672434592775 : Int) * 5) * (15692536297469936307775368808443603551646293537702890109794017620785 : Int) = (3205913074604109159297453292915712672758664785947851980320976488032 : Int) * 5 * 3138507259493987261555073761688720710329258707540578021958803524157 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH3)) = N3.frac (3205913074604109159297453292915712672758664785947851980320976488032) (15692536297469936307775368808443603551646293537702890109794017620785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15692536297469936307775368808443603551646293537702890109794017620785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15692536297469936307775368808443603551646293537702890109794017620785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3205913074604109159297453292915712672758664785947851980320976488032 : Int) * 15692536297469936307775368808443603551646293537702890109794017620785 = (3205913074604109159297453292915712672758664785947851980320976488032 : Int) * 15692536297469936307775368808443603551646293537702890109794017620785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH3)) = q11EdgeS005G003082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P06LogY ^ 2) 2 3 q11EdgeS005G003082P06LogH3 q11EdgeS005G003082P06LogH2 q11EdgeS005G003082P06LogH3_exact hBridge32
theorem q11EdgeS005G003082P06LogH1_exact : hsum (q11EdgeS005G003082P06LogY ^ 2) 1 5 = q11EdgeS005G003082P06LogH1 := by
  have hBridge1 : q11EdgeS005G003082P06LogY = N3.frac (-10055423145) (58664053591) := by simp only [q11EdgeS005G003082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10055423145 : Int) * (-10055423145 : Int) * (3441471183727719995281 : Int) = (101111534625001691025 : Int) * 58664053591 * 58664053591 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) = N3.frac (101111534625001691025) (3441471183727719995281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P06LogY ^ 2) = (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) := pow_two q11EdgeS005G003082P06LogY
  have hBridge8 : (q11EdgeS005G003082P06LogY ^ 2) = N3.frac (101111534625001691025) (3441471183727719995281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P06LogH1 = N3.frac (10995575167977362218103263413746669201367643246604153320746252472950944775739297614090797) (32403246880406444431437656312153622393933471112993377541026063416403098048120814628509351) := by simp only [q11EdgeS005G003082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P06LogH2 = N3.frac (3205913074604109159297453292915712672758664785947851980320976488032) (15692536297469936307775368808443603551646293537702890109794017620785) := by simp only [q11EdgeS005G003082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15692536297469936307775368808443603551646293537702890109794017620785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10801082293468814810479218770717874131311157037664459180342021138801032682706938209503117 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (101111534625001691025 : Int) * (3205913074604109159297453292915712672758664785947851980320976488032 : Int) * (10801082293468814810479218770717874131311157037664459180342021138801032682706938209503117 : Int) = (64830958169515802541348214342931690018828736313231380134743778049970697677453134862560 : Int) * 3441471183727719995281 * 15692536297469936307775368808443603551646293537702890109794017620785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH2) = N3.frac (64830958169515802541348214342931690018828736313231380134743778049970697677453134862560) (10801082293468814810479218770717874131311157037664459180342021138801032682706938209503117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10801082293468814810479218770717874131311157037664459180342021138801032682706938209503117 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (32403246880406444431437656312153622393933471112993377541026063416403098048120814628509351 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10801082293468814810479218770717874131311157037664459180342021138801032682706938209503117 + (64830958169515802541348214342931690018828736313231380134743778049970697677453134862560 : Int) * 3) * (32403246880406444431437656312153622393933471112993377541026063416403098048120814628509351 : Int) = (10995575167977362218103263413746669201367643246604153320746252472950944775739297614090797 : Int) * 3 * 10801082293468814810479218770717874131311157037664459180342021138801032682706938209503117 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH2)) = N3.frac (10995575167977362218103263413746669201367643246604153320746252472950944775739297614090797) (32403246880406444431437656312153622393933471112993377541026063416403098048120814628509351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32403246880406444431437656312153622393933471112993377541026063416403098048120814628509351 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32403246880406444431437656312153622393933471112993377541026063416403098048120814628509351 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10995575167977362218103263413746669201367643246604153320746252472950944775739297614090797 : Int) * 32403246880406444431437656312153622393933471112993377541026063416403098048120814628509351 = (10995575167977362218103263413746669201367643246604153320746252472950944775739297614090797 : Int) * 32403246880406444431437656312153622393933471112993377541026063416403098048120814628509351 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH2)) = q11EdgeS005G003082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P06LogY ^ 2) 1 4 q11EdgeS005G003082P06LogH2 q11EdgeS005G003082P06LogH1 q11EdgeS005G003082P06LogH2_exact hBridge32
theorem q11EdgeS005G003082P06LogH0_exact : hsum (q11EdgeS005G003082P06LogY ^ 2) 0 6 = q11EdgeS005G003082P06LogH0 := by
  have hBridge1 : q11EdgeS005G003082P06LogY = N3.frac (-10055423145) (58664053591) := by simp only [q11EdgeS005G003082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-10055423145 : Int) * (-10055423145 : Int) * (3441471183727719995281 : Int) = (101111534625001691025 : Int) * 58664053591 * 58664053591 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) = N3.frac (101111534625001691025) (3441471183727719995281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P06LogY ^ 2) = (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) := pow_two q11EdgeS005G003082P06LogY
  have hBridge8 : (q11EdgeS005G003082P06LogY ^ 2) = N3.frac (101111534625001691025) (3441471183727719995281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P06LogH0 = N3.frac (37542206625817556116702127507248677009771722864811638901178150849322556747121471672874584049404675890224789852) (37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877) := by simp only [q11EdgeS005G003082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P06LogH1 = N3.frac (10995575167977362218103263413746669201367643246604153320746252472950944775739297614090797) (32403246880406444431437656312153622393933471112993377541026063416403098048120814628509351) := by simp only [q11EdgeS005G003082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32403246880406444431437656312153622393933471112993377541026063416403098048120814628509351 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (101111534625001691025 : Int) * (10995575167977362218103263413746669201367643246604153320746252472950944775739297614090797 : Int) * (37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877 : Int) = (370593159772917281641471116467828970667839929481649834959454842182046847850071640850570301101697997629998975 : Int) * 3441471183727719995281 * 32403246880406444431437656312153622393933471112993377541026063416403098048120814628509351 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH1) = N3.frac (370593159772917281641471116467828970667839929481649834959454842182046847850071640850570301101697997629998975) (37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877 + (370593159772917281641471116467828970667839929481649834959454842182046847850071640850570301101697997629998975 : Int) * 1) * (37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877 : Int) = (37542206625817556116702127507248677009771722864811638901178150849322556747121471672874584049404675890224789852 : Int) * 1 * 37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH1)) = N3.frac (37542206625817556116702127507248677009771722864811638901178150849322556747121471672874584049404675890224789852) (37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37542206625817556116702127507248677009771722864811638901178150849322556747121471672874584049404675890224789852 : Int) * 37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877 = (37542206625817556116702127507248677009771722864811638901178150849322556747121471672874584049404675890224789852 : Int) * 37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P06LogY ^ 2) * q11EdgeS005G003082P06LogH1)) = q11EdgeS005G003082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P06LogY ^ 2) 0 5 q11EdgeS005G003082P06LogH1 q11EdgeS005G003082P06LogH0 q11EdgeS005G003082P06LogH1_exact hBridge32
theorem q11EdgeS005G003082P06LogP0_exact : (q11EdgeS005G003082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P06LogP0 := by
  have hBridge1 : q11EdgeS005G003082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G003082P06LogP1_exact : (q11EdgeS005G003082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P06LogP1 := by
  have hBridge1 : q11EdgeS005G003082P06LogP1 = N3.frac (101111534625001691025) (3441471183727719995281) := by simp only [q11EdgeS005G003082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P06LogY = N3.frac (-10055423145) (58664053591) := by simp only [q11EdgeS005G003082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10055423145 : Int) * (-10055423145 : Int) * (3441471183727719995281 : Int) = (101111534625001691025 : Int) * 58664053591 * 58664053591 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) = N3.frac (101111534625001691025) (3441471183727719995281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P06LogY ^ 2) = (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) := pow_two q11EdgeS005G003082P06LogY
  have hBridge10 : (q11EdgeS005G003082P06LogY ^ 2) = N3.frac (101111534625001691025) (3441471183727719995281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (101111534625001691025 : Int) * (3441471183727719995281 : Int) = (101111534625001691025 : Int) * 1 * 3441471183727719995281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P06LogP0 * (q11EdgeS005G003082P06LogY ^ 2)) = N3.frac (101111534625001691025) (3441471183727719995281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (101111534625001691025 : Int) * 3441471183727719995281 = (101111534625001691025 : Int) * 3441471183727719995281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P06LogP0 * (q11EdgeS005G003082P06LogY ^ 2)) = q11EdgeS005G003082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P06LogY ^ 2) 0 q11EdgeS005G003082P06LogP0 q11EdgeS005G003082P06LogP1 q11EdgeS005G003082P06LogP0_exact hBridge19
theorem q11EdgeS005G003082P06LogP2_exact : (q11EdgeS005G003082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P06LogP2 := by
  have hBridge1 : q11EdgeS005G003082P06LogP2 = N3.frac (10223542434222915854890678484109565550625) (11843723908428274275634491366377778662268961) := by simp only [q11EdgeS005G003082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P06LogP1 = N3.frac (101111534625001691025) (3441471183727719995281) := by simp only [q11EdgeS005G003082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P06LogY = N3.frac (-10055423145) (58664053591) := by simp only [q11EdgeS005G003082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10055423145 : Int) * (-10055423145 : Int) * (3441471183727719995281 : Int) = (101111534625001691025 : Int) * 58664053591 * 58664053591 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) = N3.frac (101111534625001691025) (3441471183727719995281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P06LogY ^ 2) = (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) := pow_two q11EdgeS005G003082P06LogY
  have hBridge10 : (q11EdgeS005G003082P06LogY ^ 2) = N3.frac (101111534625001691025) (3441471183727719995281) := hBridge9.trans hBridge8
  have hInt11 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11843723908428274275634491366377778662268961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (101111534625001691025 : Int) * (101111534625001691025 : Int) * (11843723908428274275634491366377778662268961 : Int) = (10223542434222915854890678484109565550625 : Int) * 3441471183727719995281 * 3441471183727719995281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P06LogP1 * (q11EdgeS005G003082P06LogY ^ 2)) = N3.frac (10223542434222915854890678484109565550625) (11843723908428274275634491366377778662268961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11843723908428274275634491366377778662268961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11843723908428274275634491366377778662268961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10223542434222915854890678484109565550625 : Int) * 11843723908428274275634491366377778662268961 = (10223542434222915854890678484109565550625 : Int) * 11843723908428274275634491366377778662268961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P06LogP1 * (q11EdgeS005G003082P06LogY ^ 2)) = q11EdgeS005G003082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P06LogY ^ 2) 1 q11EdgeS005G003082P06LogP1 q11EdgeS005G003082P06LogP2 q11EdgeS005G003082P06LogP1_exact hBridge19
theorem q11EdgeS005G003082P06LogP3_exact : (q11EdgeS005G003082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P06LogP3 := by
  have hBridge1 : q11EdgeS005G003082P06LogP3 = N3.frac (1033718064828104429696085144942070365975310469268710245640625) (40759834538882951448767191710243126108172191007020493791672773041) := by simp only [q11EdgeS005G003082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P06LogP2 = N3.frac (10223542434222915854890678484109565550625) (11843723908428274275634491366377778662268961) := by simp only [q11EdgeS005G003082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P06LogY = N3.frac (-10055423145) (58664053591) := by simp only [q11EdgeS005G003082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10055423145 : Int) * (-10055423145 : Int) * (3441471183727719995281 : Int) = (101111534625001691025 : Int) * 58664053591 * 58664053591 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) = N3.frac (101111534625001691025) (3441471183727719995281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P06LogY ^ 2) = (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) := pow_two q11EdgeS005G003082P06LogY
  have hBridge10 : (q11EdgeS005G003082P06LogY ^ 2) = N3.frac (101111534625001691025) (3441471183727719995281) := hBridge9.trans hBridge8
  have hInt11 : (11843723908428274275634491366377778662268961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40759834538882951448767191710243126108172191007020493791672773041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10223542434222915854890678484109565550625 : Int) * (101111534625001691025 : Int) * (40759834538882951448767191710243126108172191007020493791672773041 : Int) = (1033718064828104429696085144942070365975310469268710245640625 : Int) * 11843723908428274275634491366377778662268961 * 3441471183727719995281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P06LogP2 * (q11EdgeS005G003082P06LogY ^ 2)) = N3.frac (1033718064828104429696085144942070365975310469268710245640625) (40759834538882951448767191710243126108172191007020493791672773041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40759834538882951448767191710243126108172191007020493791672773041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40759834538882951448767191710243126108172191007020493791672773041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1033718064828104429696085144942070365975310469268710245640625 : Int) * 40759834538882951448767191710243126108172191007020493791672773041 = (1033718064828104429696085144942070365975310469268710245640625 : Int) * 40759834538882951448767191710243126108172191007020493791672773041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P06LogP2 * (q11EdgeS005G003082P06LogY ^ 2)) = q11EdgeS005G003082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P06LogY ^ 2) 2 q11EdgeS005G003082P06LogP2 q11EdgeS005G003082P06LogP3 q11EdgeS005G003082P06LogP2_exact hBridge19
theorem q11EdgeS005G003082P06LogP4_exact : (q11EdgeS005G003082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P06LogP4 := by
  have hBridge1 : q11EdgeS005G003082P06LogP4 = N3.frac (104520819904356623759422167305051518250881252073128817830570605114883759437890625) (140273796019075517019210633385946417289755286203434534809636638166247177697492704019521) := by simp only [q11EdgeS005G003082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P06LogP3 = N3.frac (1033718064828104429696085144942070365975310469268710245640625) (40759834538882951448767191710243126108172191007020493791672773041) := by simp only [q11EdgeS005G003082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P06LogY = N3.frac (-10055423145) (58664053591) := by simp only [q11EdgeS005G003082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10055423145 : Int) * (-10055423145 : Int) * (3441471183727719995281 : Int) = (101111534625001691025 : Int) * 58664053591 * 58664053591 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) = N3.frac (101111534625001691025) (3441471183727719995281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P06LogY ^ 2) = (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) := pow_two q11EdgeS005G003082P06LogY
  have hBridge10 : (q11EdgeS005G003082P06LogY ^ 2) = N3.frac (101111534625001691025) (3441471183727719995281) := hBridge9.trans hBridge8
  have hInt11 : (40759834538882951448767191710243126108172191007020493791672773041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (140273796019075517019210633385946417289755286203434534809636638166247177697492704019521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1033718064828104429696085144942070365975310469268710245640625 : Int) * (101111534625001691025 : Int) * (140273796019075517019210633385946417289755286203434534809636638166247177697492704019521 : Int) = (104520819904356623759422167305051518250881252073128817830570605114883759437890625 : Int) * 40759834538882951448767191710243126108172191007020493791672773041 * 3441471183727719995281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P06LogP3 * (q11EdgeS005G003082P06LogY ^ 2)) = N3.frac (104520819904356623759422167305051518250881252073128817830570605114883759437890625) (140273796019075517019210633385946417289755286203434534809636638166247177697492704019521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (140273796019075517019210633385946417289755286203434534809636638166247177697492704019521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (140273796019075517019210633385946417289755286203434534809636638166247177697492704019521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (104520819904356623759422167305051518250881252073128817830570605114883759437890625 : Int) * 140273796019075517019210633385946417289755286203434534809636638166247177697492704019521 = (104520819904356623759422167305051518250881252073128817830570605114883759437890625 : Int) * 140273796019075517019210633385946417289755286203434534809636638166247177697492704019521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P06LogP3 * (q11EdgeS005G003082P06LogY ^ 2)) = q11EdgeS005G003082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P06LogY ^ 2) 3 q11EdgeS005G003082P06LogP3 q11EdgeS005G003082P06LogP4 q11EdgeS005G003082P06LogP3_exact hBridge19
theorem q11EdgeS005G003082P06LogP5_exact : (q11EdgeS005G003082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P06LogP5 := by
  have hBridge1 : q11EdgeS005G003082P06LogP5 = N3.frac (10568260500792920698918390904116952301903266180499167692630344085239943285911962862959694083994140625) (482748226831748556299489044036114909598751726432857000859983065027798829860667532883428749977960751851880401) := by simp only [q11EdgeS005G003082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P06LogP4 = N3.frac (104520819904356623759422167305051518250881252073128817830570605114883759437890625) (140273796019075517019210633385946417289755286203434534809636638166247177697492704019521) := by simp only [q11EdgeS005G003082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P06LogY = N3.frac (-10055423145) (58664053591) := by simp only [q11EdgeS005G003082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10055423145 : Int) * (-10055423145 : Int) * (3441471183727719995281 : Int) = (101111534625001691025 : Int) * 58664053591 * 58664053591 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) = N3.frac (101111534625001691025) (3441471183727719995281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P06LogY ^ 2) = (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) := pow_two q11EdgeS005G003082P06LogY
  have hBridge10 : (q11EdgeS005G003082P06LogY ^ 2) = N3.frac (101111534625001691025) (3441471183727719995281) := hBridge9.trans hBridge8
  have hInt11 : (140273796019075517019210633385946417289755286203434534809636638166247177697492704019521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (482748226831748556299489044036114909598751726432857000859983065027798829860667532883428749977960751851880401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (104520819904356623759422167305051518250881252073128817830570605114883759437890625 : Int) * (101111534625001691025 : Int) * (482748226831748556299489044036114909598751726432857000859983065027798829860667532883428749977960751851880401 : Int) = (10568260500792920698918390904116952301903266180499167692630344085239943285911962862959694083994140625 : Int) * 140273796019075517019210633385946417289755286203434534809636638166247177697492704019521 * 3441471183727719995281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P06LogP4 * (q11EdgeS005G003082P06LogY ^ 2)) = N3.frac (10568260500792920698918390904116952301903266180499167692630344085239943285911962862959694083994140625) (482748226831748556299489044036114909598751726432857000859983065027798829860667532883428749977960751851880401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (482748226831748556299489044036114909598751726432857000859983065027798829860667532883428749977960751851880401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (482748226831748556299489044036114909598751726432857000859983065027798829860667532883428749977960751851880401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10568260500792920698918390904116952301903266180499167692630344085239943285911962862959694083994140625 : Int) * 482748226831748556299489044036114909598751726432857000859983065027798829860667532883428749977960751851880401 = (10568260500792920698918390904116952301903266180499167692630344085239943285911962862959694083994140625 : Int) * 482748226831748556299489044036114909598751726432857000859983065027798829860667532883428749977960751851880401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P06LogP4 * (q11EdgeS005G003082P06LogY ^ 2)) = q11EdgeS005G003082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P06LogY ^ 2) 4 q11EdgeS005G003082P06LogP4 q11EdgeS005G003082P06LogP5 q11EdgeS005G003082P06LogP4_exact hBridge19
theorem q11EdgeS005G003082P06LogP6_exact : (q11EdgeS005G003082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P06LogP6 := by
  have hBridge1 : q11EdgeS005G003082P06LogP6 = N3.frac (1068573037551961112396279435299631166195344186179399419907767271905449907214130450594958297630181544518495026816650390625) (1661364111637115583358455839645750202609426902496954100782647235790359455910376900162047240200302494860321611595638000426696387681) := by simp only [q11EdgeS005G003082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P06LogP5 = N3.frac (10568260500792920698918390904116952301903266180499167692630344085239943285911962862959694083994140625) (482748226831748556299489044036114909598751726432857000859983065027798829860667532883428749977960751851880401) := by simp only [q11EdgeS005G003082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P06LogY = N3.frac (-10055423145) (58664053591) := by simp only [q11EdgeS005G003082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-10055423145 : Int) * (-10055423145 : Int) * (3441471183727719995281 : Int) = (101111534625001691025 : Int) * 58664053591 * 58664053591 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) = N3.frac (101111534625001691025) (3441471183727719995281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P06LogY ^ 2) = (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) := pow_two q11EdgeS005G003082P06LogY
  have hBridge10 : (q11EdgeS005G003082P06LogY ^ 2) = N3.frac (101111534625001691025) (3441471183727719995281) := hBridge9.trans hBridge8
  have hInt11 : (482748226831748556299489044036114909598751726432857000859983065027798829860667532883428749977960751851880401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1661364111637115583358455839645750202609426902496954100782647235790359455910376900162047240200302494860321611595638000426696387681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10568260500792920698918390904116952301903266180499167692630344085239943285911962862959694083994140625 : Int) * (101111534625001691025 : Int) * (1661364111637115583358455839645750202609426902496954100782647235790359455910376900162047240200302494860321611595638000426696387681 : Int) = (1068573037551961112396279435299631166195344186179399419907767271905449907214130450594958297630181544518495026816650390625 : Int) * 482748226831748556299489044036114909598751726432857000859983065027798829860667532883428749977960751851880401 * 3441471183727719995281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P06LogP5 * (q11EdgeS005G003082P06LogY ^ 2)) = N3.frac (1068573037551961112396279435299631166195344186179399419907767271905449907214130450594958297630181544518495026816650390625) (1661364111637115583358455839645750202609426902496954100782647235790359455910376900162047240200302494860321611595638000426696387681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1661364111637115583358455839645750202609426902496954100782647235790359455910376900162047240200302494860321611595638000426696387681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1661364111637115583358455839645750202609426902496954100782647235790359455910376900162047240200302494860321611595638000426696387681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1068573037551961112396279435299631166195344186179399419907767271905449907214130450594958297630181544518495026816650390625 : Int) * 1661364111637115583358455839645750202609426902496954100782647235790359455910376900162047240200302494860321611595638000426696387681 = (1068573037551961112396279435299631166195344186179399419907767271905449907214130450594958297630181544518495026816650390625 : Int) * 1661364111637115583358455839645750202609426902496954100782647235790359455910376900162047240200302494860321611595638000426696387681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P06LogP5 * (q11EdgeS005G003082P06LogY ^ 2)) = q11EdgeS005G003082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P06LogY ^ 2) 5 q11EdgeS005G003082P06LogP5 q11EdgeS005G003082P06LogP6 q11EdgeS005G003082P06LogP5_exact hBridge19
def q11EdgeS005G003082P06LogPositive : QI := ⟨((190718875435 : Rat) / 549755813888), ((95359437843 : Rat) / 274877906944)⟩
theorem q11EdgeS005G003082P06LogPositive_exact : logPos q11EdgeS005G003082P06LogArgument q11EdgeS005G003082P06LogK = q11EdgeS005G003082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G003082P06LogArgument q11EdgeS005G003082P06LogK q11EdgeS005G003082P06LogDown q11EdgeS005G003082P06LogUp q11EdgeS005G003082P06LogY q11EdgeS005G003082P06LogH0 q11EdgeS005G003082P06LogP6 q11EdgeS005G003082P06LogPositive
    q11EdgeS005G003082P06LogDown_exact q11EdgeS005G003082P06LogUp_exact q11EdgeS005G003082P06LogY_exact q11EdgeS005G003082P06LogH0_exact q11EdgeS005G003082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P06LogDown = N3.frac (24304315223) (34359738368) := by simp only [q11EdgeS005G003082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P06LogUp = N3.frac (777738087137) (1099511627776) := by simp only [q11EdgeS005G003082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P06LogY = N3.frac (-10055423145) (58664053591) := by simp only [q11EdgeS005G003082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G003082P06LogH0 = N3.frac (37542206625817556116702127507248677009771722864811638901178150849322556747121471672874584049404675890224789852) (37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877) := by simp only [q11EdgeS005G003082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P06LogP6 = N3.frac (1068573037551961112396279435299631166195344186179399419907767271905449907214130450594958297630181544518495026816650390625) (1661364111637115583358455839645750202609426902496954100782647235790359455910376900162047240200302494860321611595638000426696387681) := by simp only [q11EdgeS005G003082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 34359738368 < (24304315223 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G003082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (58664053591 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-10055423145 : Int) * 1 < (0 : Int) * 58664053591 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G003082P06LogY) = N3.frac (10055423145) (58664053591) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10055423145) (58664053591))
  have hInt18 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2180637524435979951418238156244404307702417452134388865850097630289028591397923423332255858729366680396069054055765889307 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-10055423145 : Int) * (37542206625817556116702127507248677009771722864811638901178150849322556747121471672874584049404675890224789852 : Int) * (2180637524435979951418238156244404307702417452134388865850097630289028591397923423332255858729366680396069054055765889307 : Int) = (-377502773419618208323222894007129502074687973261352659872289145818579444685581158385884961132631601417789831130561924540 : Int) * 58664053591 * 37171613466044638835060656390780848039103882935329989066218696007140509899271400032024013748302977892594790877 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogH0) = N3.frac (-377502773419618208323222894007129502074687973261352659872289145818579444685581158385884961132631601417789831130561924540) (2180637524435979951418238156244404307702417452134388865850097630289028591397923423332255858729366680396069054055765889307) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2180637524435979951418238156244404307702417452134388865850097630289028591397923423332255858729366680396069054055765889307 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2180637524435979951418238156244404307702417452134388865850097630289028591397923423332255858729366680396069054055765889307 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-377502773419618208323222894007129502074687973261352659872289145818579444685581158385884961132631601417789831130561924540 : Int) * (2180637524435979951418238156244404307702417452134388865850097630289028591397923423332255858729366680396069054055765889307 : Int) = (-755005546839236416646445788014259004149375946522705319744578291637158889371162316771769922265263202835579662261123849080 : Int) * 1 * 2180637524435979951418238156244404307702417452134388865850097630289028591397923423332255858729366680396069054055765889307 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogH0)) = N3.frac (-755005546839236416646445788014259004149375946522705319744578291637158889371162316771769922265263202835579662261123849080) (2180637524435979951418238156244404307702417452134388865850097630289028591397923423332255858729366680396069054055765889307) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1661364111637115583358455839645750202609426902496954100782647235790359455910376900162047240200302494860321611595638000426696387681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (97462353279243855326801681139985192341278527849878447082580432483253660362679952164114795883384195132896909082141994678867797754004296212471 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10055423145 : Int) * (1068573037551961112396279435299631166195344186179399419907767271905449907214130450594958297630181544518495026816650390625 : Int) * (97462353279243855326801681139985192341278527849878447082580432483253660362679952164114795883384195132896909082141994678867797754004296212471 : Int) = (10744954053922943909729494645599441238524005520949522049140136791191569248639069803961822686300326153303122773219542009263916015625 : Int) * 58664053591 * 1661364111637115583358455839645750202609426902496954100782647235790359455910376900162047240200302494860321611595638000426696387681 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G003082P06LogY) * q11EdgeS005G003082P06LogP6) = N3.frac (10744954053922943909729494645599441238524005520949522049140136791191569248639069803961822686300326153303122773219542009263916015625) (97462353279243855326801681139985192341278527849878447082580432483253660362679952164114795883384195132896909082141994678867797754004296212471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (58664053591 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-10055423145 : Int) * (-10055423145 : Int) * (3441471183727719995281 : Int) = (101111534625001691025 : Int) * 58664053591 * 58664053591 := by decide +kernel
  have hBridge37 : (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) = N3.frac (101111534625001691025) (3441471183727719995281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G003082P06LogY ^ 2) = (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogY) := pow_two q11EdgeS005G003082P06LogY
  have hBridge39 : (q11EdgeS005G003082P06LogY ^ 2) = N3.frac (101111534625001691025) (3441471183727719995281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3441471183727719995281 - (101111534625001691025 : Int) * 1) * (3441471183727719995281 : Int) = (3340359649102718304256 : Int) * 1 * 3441471183727719995281 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G003082P06LogY ^ 2)) = N3.frac (3340359649102718304256) (3441471183727719995281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (97462353279243855326801681139985192341278527849878447082580432483253660362679952164114795883384195132896909082141994678867797754004296212471 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3441471183727719995281 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (94598877869418055872695177704341041780928783699209811076826034792870135202444999295596202509192891132414416189929770183280384995479777181696 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3340359649102718304256 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (10744954053922943909729494645599441238524005520949522049140136791191569248639069803961822686300326153303122773219542009263916015625 : Int) * 3441471183727719995281 * (94598877869418055872695177704341041780928783699209811076826034792870135202444999295596202509192891132414416189929770183280384995479777181696 : Int) = (10744954053922943909729494645599441238524005520949522049140136791191569248639069803961822686300326153303122773219542009263916015625 : Int) * 97462353279243855326801681139985192341278527849878447082580432483253660362679952164114795883384195132896909082141994678867797754004296212471 * (3340359649102718304256 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G003082P06LogY) * q11EdgeS005G003082P06LogP6) / ((1 : Rat) - (q11EdgeS005G003082P06LogY ^ 2))) = N3.frac (10744954053922943909729494645599441238524005520949522049140136791191569248639069803961822686300326153303122773219542009263916015625) (94598877869418055872695177704341041780928783699209811076826034792870135202444999295596202509192891132414416189929770183280384995479777181696) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (94598877869418055872695177704341041780928783699209811076826034792870135202444999295596202509192891132414416189929770183280384995479777181696 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (47299438934709027936347588852170520890464391849604905538413017396435067601222499647798101254596445566207208094964885091640192497739888590848 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (10744954053922943909729494645599441238524005520949522049140136791191569248639069803961822686300326153303122773219542009263916015625 : Int) * (47299438934709027936347588852170520890464391849604905538413017396435067601222499647798101254596445566207208094964885091640192497739888590848 : Int) = (10744954053922943909729494645599441238524005520949522049140136791191569248639069803961822686300326153303122773219542009263916015625 : Int) * 1 * 94598877869418055872695177704341041780928783699209811076826034792870135202444999295596202509192891132414416189929770183280384995479777181696 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G003082P06LogY) * q11EdgeS005G003082P06LogP6) / ((1 : Rat) - (q11EdgeS005G003082P06LogY ^ 2)))) = N3.frac (10744954053922943909729494645599441238524005520949522049140136791191569248639069803961822686300326153303122773219542009263916015625) (47299438934709027936347588852170520890464391849604905538413017396435067601222499647798101254596445566207208094964885091640192497739888590848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G003082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G003082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G003082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G003082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((777738087137 : Int) * 34359738368 - (24304315223 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge71 : (q11EdgeS005G003082P06LogUp - q11EdgeS005G003082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (777738087136 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (24304315223 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 34359738368 * (777738087136 : Int) = (1 : Int) * 1099511627776 * (24304315223 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082P06LogUp - q11EdgeS005G003082P06LogDown) / q11EdgeS005G003082P06LogDown) = N3.frac (1) (777738087136) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2180637524435979951418238156244404307702417452134388865850097630289028591397923423332255858729366680396069054055765889307 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (47299438934709027936347588852170520890464391849604905538413017396435067601222499647798101254596445566207208094964885091640192497739888590848 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-755005546839236416646445788014259004149375946522705319744578291637158889371162316771769922265263202835579662261123849080 : Int) * 47299438934709027936347588852170520890464391849604905538413017396435067601222499647798101254596445566207208094964885091640192497739888590848 - (10744954053922943909729494645599441238524005520949522049140136791191569248639069803961822686300326153303122773219542009263916015625 : Int) * 2180637524435979951418238156244404307702417452134388865850097630289028591397923423332255858729366680396069054055765889307) * (3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296 : Int) = (-1260995032582620314958236558505492795576035632741463363783052968859727063033692819309017517911698542696797843679786613812235541398470166045365 : Int) * 2180637524435979951418238156244404307702417452134388865850097630289028591397923423332255858729366680396069054055765889307 * 47299438934709027936347588852170520890464391849604905538413017396435067601222499647798101254596445566207208094964885091640192497739888590848 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082P06LogY) * q11EdgeS005G003082P06LogP6) / ((1 : Rat) - (q11EdgeS005G003082P06LogY ^ 2))))) = N3.frac (-1260995032582620314958236558505492795576035632741463363783052968859727063033692819309017517911698542696797843679786613812235541398470166045365) (3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G003082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1736668013559625220822698756035389951975707136354245055416966600191831686636987911644198320676768450068452369362018657711169634974466048000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1260995032582620314958236558505492795576035632741463363783052968859727063033692819309017517911698542696797843679786613812235541398470166045365 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296) * (1736668013559625220822698756035389951975707136354245055416966600191831686636987911644198320676768450068452369362018657711169634974466048000000000000000000000 : Int) = (602477249322541404706286857862209818679134224806557167076426027951083879830736578097160118744964417184086959438759935518498198046340203578272777991086408391 : Int) * 3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082P06LogY) * q11EdgeS005G003082P06LogP6) / ((1 : Rat) - (q11EdgeS005G003082P06LogY ^ 2))))) + ((q11EdgeS005G003082P06LogK : Rat) * L2.lo)) = N3.frac (602477249322541404706286857862209818679134224806557167076426027951083879830736578097160118744964417184086959438759935518498198046340203578272777991086408391) (1736668013559625220822698756035389951975707136354245055416966600191831686636987911644198320676768450068452369362018657711169634974466048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2180637524435979951418238156244404307702417452134388865850097630289028591397923423332255858729366680396069054055765889307 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (47299438934709027936347588852170520890464391849604905538413017396435067601222499647798101254596445566207208094964885091640192497739888590848 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-755005546839236416646445788014259004149375946522705319744578291637158889371162316771769922265263202835579662261123849080 : Int) * 47299438934709027936347588852170520890464391849604905538413017396435067601222499647798101254596445566207208094964885091640192497739888590848 + (10744954053922943909729494645599441238524005520949522049140136791191569248639069803961822686300326153303122773219542009263916015625 : Int) * 2180637524435979951418238156244404307702417452134388865850097630289028591397923423332255858729366680396069054055765889307) * (3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296 : Int) = (-1260995030927897390654103196407150620153721682008766513556826573292145997190191155018600768101577849006547616071105706736426071971827099639115 : Int) * 2180637524435979951418238156244404307702417452134388865850097630289028591397923423332255858729366680396069054055765889307 * 47299438934709027936347588852170520890464391849604905538413017396435067601222499647798101254596445566207208094964885091640192497739888590848 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P06LogY) * q11EdgeS005G003082P06LogP6) / ((1 : Rat) - (q11EdgeS005G003082P06LogY ^ 2))))) = N3.frac (-1260995030927897390654103196407150620153721682008766513556826573292145997190191155018600768101577849006547616071105706736426071971827099639115) (3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (777738087136 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1260995030927897390654103196407150620153721682008766513556826573292145997190191155018600768101577849006547616071105706736426071971827099639115 : Int) * 777738087136 + (1 : Int) * 3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296) * (3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296 : Int) = (-1260995030923214507228161729038624119304217154666474811628298150504259646909941916604769254088815647878974103067559106279362486644424139087179 : Int) * 3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296 * 777738087136 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P06LogY) * q11EdgeS005G003082P06LogP6) / ((1 : Rat) - (q11EdgeS005G003082P06LogY ^ 2))))) + ((q11EdgeS005G003082P06LogUp - q11EdgeS005G003082P06LogDown) / q11EdgeS005G003082P06LogDown)) = N3.frac (-1260995030923214507228161729038624119304217154666474811628298150504259646909941916604769254088815647878974103067559106279362486644424139087179) (3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G003082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1736668013559625220822698756035389951975707136354245055416966600191831686636987911644198320676768450068452369362018657711169634974466048000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1260995030923214507228161729038624119304217154666474811628298150504259646909941916604769254088815647878974103067559106279362486644424139087179 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296) * (1736668013559625220822698756035389951975707136354245055416966600191831686636987911644198320676768450068452369362018657711169634974466048000000000000000000000 : Int) = (602477250113807754371793643381257208388090582007468537479391848515300013830660620342917109191139528616498245987770896021824141887014757978832343927330405689 : Int) * 3642056797972595151098764341617130108565758172419577726457802339525500205294132472880453796603926308597955023312296152056294822325971421495296 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P06LogY) * q11EdgeS005G003082P06LogP6) / ((1 : Rat) - (q11EdgeS005G003082P06LogY ^ 2))))) + ((q11EdgeS005G003082P06LogUp - q11EdgeS005G003082P06LogDown) / q11EdgeS005G003082P06LogDown)) + ((q11EdgeS005G003082P06LogK : Rat) * L2.hi)) = N3.frac (602477250113807754371793643381257208388090582007468537479391848515300013830660620342917109191139528616498245987770896021824141887014757978832343927330405689) (1736668013559625220822698756035389951975707136354245055416966600191831686636987911644198320676768450068452369362018657711169634974466048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1736668013559625220822698756035389951975707136354245055416966600191831686636987911644198320676768450068452369362018657711169634974466048000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (381437750870 : Int) * 1736668013559625220822698756035389951975707136354245055416966600191831686636987911644198320676768450068452369362018657711169634974466048000000000000000000000 ≤ (602477249322541404706286857862209818679134224806557167076426027951083879830736578097160118744964417184086959438759935518498198046340203578272777991086408391 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (602477249322541404706286857862209818679134224806557167076426027951083879830736578097160118744964417184086959438759935518498198046340203578272777991086408391 : Int) * 1099511627776 < ((381437750870 : Int)+1) * 1736668013559625220822698756035389951975707136354245055416966600191831686636987911644198320676768450068452369362018657711169634974466048000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082P06LogY) * q11EdgeS005G003082P06LogP6) / ((1 : Rat) - (q11EdgeS005G003082P06LogY ^ 2))))) + ((q11EdgeS005G003082P06LogK : Rat) * L2.lo))) = N3.frac (381437750870) 1099511627776 := root129_rdn_cert (381437750870 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1736668013559625220822698756035389951975707136354245055416966600191831686636987911644198320676768450068452369362018657711169634974466048000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((381437751372 : Int)-1) * 1736668013559625220822698756035389951975707136354245055416966600191831686636987911644198320676768450068452369362018657711169634974466048000000000000000000000 < (602477250113807754371793643381257208388090582007468537479391848515300013830660620342917109191139528616498245987770896021824141887014757978832343927330405689 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (602477250113807754371793643381257208388090582007468537479391848515300013830660620342917109191139528616498245987770896021824141887014757978832343927330405689 : Int) * 1099511627776 ≤ (381437751372 : Int) * 1736668013559625220822698756035389951975707136354245055416966600191831686636987911644198320676768450068452369362018657711169634974466048000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P06LogY) * q11EdgeS005G003082P06LogP6) / ((1 : Rat) - (q11EdgeS005G003082P06LogY ^ 2))))) + ((q11EdgeS005G003082P06LogUp - q11EdgeS005G003082P06LogDown) / q11EdgeS005G003082P06LogDown)) + ((q11EdgeS005G003082P06LogK : Rat) * L2.hi))) = N3.frac (381437751372) 1099511627776 := root129_rup_cert (381437751372 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G003082P06LogPositive.lo = N3.frac (190718875435) (549755813888) := by simp only [q11EdgeS005G003082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G003082P06LogPositive.hi = N3.frac (95359437843) (274877906944) := by simp only [q11EdgeS005G003082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (381437750870 : Int) * 549755813888 = (190718875435 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082P06LogY) * q11EdgeS005G003082P06LogP6) / ((1 : Rat) - (q11EdgeS005G003082P06LogY ^ 2))))) + ((q11EdgeS005G003082P06LogK : Rat) * L2.lo))) = q11EdgeS005G003082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (381437751372 : Int) * 274877906944 = (95359437843 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G003082P06LogY * q11EdgeS005G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P06LogY) * q11EdgeS005G003082P06LogP6) / ((1 : Rat) - (q11EdgeS005G003082P06LogY ^ 2))))) + ((q11EdgeS005G003082P06LogUp - q11EdgeS005G003082P06LogDown) / q11EdgeS005G003082P06LogDown)) + ((q11EdgeS005G003082P06LogK : Rat) * L2.hi))) = q11EdgeS005G003082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G003082P06LogValue : QI := ⟨((190718875435 : Rat) / 549755813888), ((95359437843 : Rat) / 274877906944)⟩
theorem q11EdgeS005G003082P06LogValue_exact : logI q11EdgeS005G003082P06LogArgument = q11EdgeS005G003082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G003082P06LogArgument q11EdgeS005G003082P06LogK q11EdgeS005G003082P06LogPositive q11EdgeS005G003082P06LogValue q11EdgeS005G003082P06LogK_exact q11EdgeS005G003082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P06LogArgument = N3.frac (95188391941506732196431370541560112394457201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (67285340335009982600929153190114580025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 67285340335009982600929153190114580025000000 < (95188391941506732196431370541560112394457201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G003082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P06LogPositive.lo = N3.frac (190718875435) (549755813888) := by simp only [q11EdgeS005G003082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G003082P06LogPositive.hi = N3.frac (95359437843) (274877906944) := by simp only [q11EdgeS005G003082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G003082P06LogValue.lo = N3.frac (190718875435) (549755813888) := by simp only [q11EdgeS005G003082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G003082P06LogValue.hi = N3.frac (95359437843) (274877906944) := by simp only [q11EdgeS005G003082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (190718875435 : Int) * 549755813888 = (190718875435 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082P06LogPositive.lo = q11EdgeS005G003082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (95359437843 : Int) * 274877906944 = (95359437843 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G003082P06LogPositive.hi = q11EdgeS005G003082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G003082P06AtanMagnitude : Rat := ((3348180630185948282649 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082P06AtanReduced : Rat := ((3348180630185948282649 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082P06AtanRatio : Rat := ((4228767129693793130596 : Rat) / 40004002194385948282649)
def q11EdgeS005G003082P06AtanDown : Rat := ((29056959149 : Rat) / 274877906944)
def q11EdgeS005G003082P06AtanUp : Rat := ((116227836597 : Rat) / 1099511627776)
def q11EdgeS005G003082P06AtanIndex : Nat := 1
theorem q11EdgeS005G003082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G003082P06AtanArgument = q11EdgeS005G003082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G003082P06AtanArgument = N3.frac (3348180630185948282649) (9163955391050000000000) := by simp only [q11EdgeS005G003082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9163955391050000000000 ≤ (3348180630185948282649 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G003082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P06AtanMagnitude = N3.frac (3348180630185948282649) (9163955391050000000000) := by simp only [q11EdgeS005G003082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3348180630185948282649 : Int) * 9163955391050000000000 = (3348180630185948282649 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P06AtanArgument = q11EdgeS005G003082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082P06AtanMagnitude = q11EdgeS005G003082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G003082P06AtanMagnitude = N3.frac (3348180630185948282649) (9163955391050000000000) := by simp only [q11EdgeS005G003082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (3348180630185948282649 : Int) * 1 ≤ (1 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G003082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P06AtanReduced = N3.frac (3348180630185948282649) (9163955391050000000000) := by simp only [q11EdgeS005G003082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3348180630185948282649 : Int) * 9163955391050000000000 = (3348180630185948282649 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P06AtanMagnitude = q11EdgeS005G003082P06AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P06AtanIndex_exact : atIdx q11EdgeS005G003082P06AtanReduced = q11EdgeS005G003082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G003082P06AtanReduced = N3.frac (3348180630185948282649) (9163955391050000000000) := by simp only [q11EdgeS005G003082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 9163955391050000000000 ≤ (3348180630185948282649 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (3348180630185948282649 : Int) * 8 < (3 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G003082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G003082P06AtanIndex]
theorem q11EdgeS005G003082P06AtanRatio_exact : (q11EdgeS005G003082P06AtanReduced - (q11EdgeS005G003082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082P06AtanReduced * ((q11EdgeS005G003082P06AtanIndex : Rat) / 4)) = q11EdgeS005G003082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G003082P06AtanReduced = N3.frac (3348180630185948282649) (9163955391050000000000) := by simp only [q11EdgeS005G003082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G003082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G003082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G003082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G003082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3348180630185948282649 : Int) * 4 - (1 : Int) * 9163955391050000000000) * (9163955391050000000000 : Int) = (1057191782423448282649 : Int) * 9163955391050000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G003082P06AtanReduced - ((q11EdgeS005G003082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1057191782423448282649) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (36655821564200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3348180630185948282649 : Int) * (1 : Int) * (36655821564200000000000 : Int) = (3348180630185948282649 : Int) * 9163955391050000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P06AtanReduced * ((q11EdgeS005G003082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (3348180630185948282649) (36655821564200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (36655821564200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36655821564200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 36655821564200000000000 + (3348180630185948282649 : Int) * 1) * (36655821564200000000000 : Int) = (40004002194385948282649 : Int) * 1 * 36655821564200000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G003082P06AtanReduced * ((q11EdgeS005G003082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (40004002194385948282649) (36655821564200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (36655821564200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (40004002194385948282649 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40004002194385948282649 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1057191782423448282649 : Int) * 36655821564200000000000 * (40004002194385948282649 : Int) = (4228767129693793130596 : Int) * 9163955391050000000000 * (40004002194385948282649 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G003082P06AtanReduced - ((q11EdgeS005G003082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P06AtanReduced * ((q11EdgeS005G003082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4228767129693793130596) (40004002194385948282649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G003082P06AtanRatio = N3.frac (4228767129693793130596) (40004002194385948282649) := by simp only [q11EdgeS005G003082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (40004002194385948282649 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (40004002194385948282649 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4228767129693793130596 : Int) * 40004002194385948282649 = (4228767129693793130596 : Int) * 40004002194385948282649 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082P06AtanReduced - ((q11EdgeS005G003082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P06AtanReduced * ((q11EdgeS005G003082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082P06AtanDown_exact : rdn q11EdgeS005G003082P06AtanRatio = q11EdgeS005G003082P06AtanDown := by
  have hBridge1 : q11EdgeS005G003082P06AtanRatio = N3.frac (4228767129693793130596) (40004002194385948282649) := by simp only [q11EdgeS005G003082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (40004002194385948282649 : Nat) := by decide +kernel
  have hInt3 : (116227836596 : Int) * 40004002194385948282649 ≤ (4228767129693793130596 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4228767129693793130596 : Int) * 1099511627776 < ((116227836596 : Int)+1) * 40004002194385948282649 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G003082P06AtanRatio) = N3.frac (116227836596) 1099511627776 := root129_rdn_cert (116227836596 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P06AtanDown = N3.frac (29056959149) (274877906944) := by simp only [q11EdgeS005G003082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (116227836596 : Int) * 274877906944 = (29056959149 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G003082P06AtanRatio) = q11EdgeS005G003082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G003082P06AtanUp_exact : rup q11EdgeS005G003082P06AtanRatio = q11EdgeS005G003082P06AtanUp := by
  have hBridge1 : q11EdgeS005G003082P06AtanRatio = N3.frac (4228767129693793130596) (40004002194385948282649) := by simp only [q11EdgeS005G003082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (40004002194385948282649 : Nat) := by decide +kernel
  have hInt3 : ((116227836597 : Int)-1) * 40004002194385948282649 < (4228767129693793130596 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4228767129693793130596 : Int) * 1099511627776 ≤ (116227836597 : Int) * 40004002194385948282649 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G003082P06AtanRatio) = N3.frac (116227836597) 1099511627776 := root129_rup_cert (116227836597 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P06AtanUp = N3.frac (116227836597) (1099511627776) := by simp only [q11EdgeS005G003082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (116227836597 : Int) * 1099511627776 = (116227836597 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G003082P06AtanRatio) = q11EdgeS005G003082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G003082P06AtanH0 : Rat := ((8501424928828378776837785124310314673065068984140300469058603557867158372621541952233615562467475470935629893247322093 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G003082P06AtanH1 : Rat := ((37394031736150032233987718581160930478670986434689065011131327087752940769091210171998238440347 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G003082P06AtanH2 : Rat := ((296566466446490060637376326303029461145049567698099165478239005692629533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G003082P06AtanH3 : Rat := ((560322856286968289114206166234491309109226856495 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G003082P06AtanH4 : Rat := ((823537739110177664372687 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G003082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P06AtanP1 : Rat := ((844306874986654804201 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G003082P06AtanP2 : Rat := ((712854099149730743877544458000913647248401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G003082P06AtanP3 : Rat := ((601867616774536143925402027813144397381800272313453871065332601 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G003082P06AtanP4 : Rat := ((508160966674574150061272737543492095566227914022201270742689328574610510718597056801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G003082P06AtanP5 : Rat := ((429043797763207334996332937610529295265064605332313304237303342513629805409316662566146740961405530421001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G003082P06AtanP6 : Rat := ((362244628121859901500335438889756908381793628951896011658977463038077956446396696677263235451820356950377098376165290753425201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G003082P06AtanH6_exact : hsum (-q11EdgeS005G003082P06AtanDown ^ 2) 6 0 = q11EdgeS005G003082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G003082P06AtanDown = N3.frac (29056959149) (274877906944) := by simp only [q11EdgeS005G003082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29056959149 : Int) * (29056959149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (844306874986654804201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P06AtanDown ^ 2) = (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) := pow_two q11EdgeS005G003082P06AtanDown
  have hBridge8 : (q11EdgeS005G003082P06AtanDown ^ 2) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P06AtanDown ^ 2)) = N3.frac (-844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G003082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G003082P06AtanH5_exact : hsum (-q11EdgeS005G003082P06AtanDown ^ 2) 5 1 = q11EdgeS005G003082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G003082P06AtanDown = N3.frac (29056959149) (274877906944) := by simp only [q11EdgeS005G003082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29056959149 : Int) * (29056959149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (844306874986654804201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P06AtanDown ^ 2) = (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) := pow_two q11EdgeS005G003082P06AtanDown
  have hBridge8 : (q11EdgeS005G003082P06AtanDown ^ 2) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P06AtanDown ^ 2)) = N3.frac (-844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-844306874986654804201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH6)) = q11EdgeS005G003082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P06AtanDown ^ 2) 5 0 q11EdgeS005G003082P06AtanH6 q11EdgeS005G003082P06AtanH5 q11EdgeS005G003082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_615d7e485f6c4dc8 : q11EdgeS005G003082P06AtanH4 = N3.frac (823537739110177664372687) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P06AtanH4_exact : hsum (-q11EdgeS005G003082P06AtanDown ^ 2) 4 2 = q11EdgeS005G003082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G003082P06AtanDown = N3.frac (29056959149) (274877906944) := by simp only [q11EdgeS005G003082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29056959149 : Int) * (29056959149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (844306874986654804201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P06AtanDown ^ 2) = (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) := pow_two q11EdgeS005G003082P06AtanDown
  have hBridge8 : (q11EdgeS005G003082P06AtanDown ^ 2) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P06AtanDown ^ 2)) = N3.frac (-844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P06AtanH4 = N3.frac (823537739110177664372687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_615d7e485f6c4dc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-844306874986654804201 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-844306874986654804201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH5) = N3.frac (-844306874986654804201) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-844306874986654804201 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823537739110177664372687 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH5)) = N3.frac (823537739110177664372687) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823537739110177664372687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823537739110177664372687 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH5)) = q11EdgeS005G003082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P06AtanDown ^ 2) 4 1 q11EdgeS005G003082P06AtanH5 q11EdgeS005G003082P06AtanH4 q11EdgeS005G003082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c33e6912d43d8970 : q11EdgeS005G003082P06AtanH3 = N3.frac (560322856286968289114206166234491309109226856495) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P06AtanH3_exact : hsum (-q11EdgeS005G003082P06AtanDown ^ 2) 3 3 = q11EdgeS005G003082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G003082P06AtanDown = N3.frac (29056959149) (274877906944) := by simp only [q11EdgeS005G003082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29056959149 : Int) * (29056959149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (844306874986654804201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P06AtanDown ^ 2) = (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) := pow_two q11EdgeS005G003082P06AtanDown
  have hBridge8 : (q11EdgeS005G003082P06AtanDown ^ 2) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P06AtanDown ^ 2)) = N3.frac (-844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P06AtanH3 = N3.frac (560322856286968289114206166234491309109226856495) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c33e6912d43d8970
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P06AtanH4 = N3.frac (823537739110177664372687) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_615d7e485f6c4dc8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-844306874986654804201 : Int) * (823537739110177664372687 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-695318574941689112125011095358394985477258087 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH4) = N3.frac (-695318574941689112125011095358394985477258087) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-695318574941689112125011095358394985477258087 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560322856286968289114206166234491309109226856495 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH4)) = N3.frac (560322856286968289114206166234491309109226856495) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560322856286968289114206166234491309109226856495 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560322856286968289114206166234491309109226856495 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH4)) = q11EdgeS005G003082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P06AtanDown ^ 2) 3 2 q11EdgeS005G003082P06AtanH4 q11EdgeS005G003082P06AtanH3 q11EdgeS005G003082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_59541146a3160cfb : q11EdgeS005G003082P06AtanH2 = N3.frac (296566466446490060637376326303029461145049567698099165478239005692629533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P06AtanH2_exact : hsum (-q11EdgeS005G003082P06AtanDown ^ 2) 2 4 = q11EdgeS005G003082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G003082P06AtanDown = N3.frac (29056959149) (274877906944) := by simp only [q11EdgeS005G003082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29056959149 : Int) * (29056959149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (844306874986654804201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P06AtanDown ^ 2) = (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) := pow_two q11EdgeS005G003082P06AtanDown
  have hBridge8 : (q11EdgeS005G003082P06AtanDown ^ 2) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P06AtanDown ^ 2)) = N3.frac (-844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P06AtanH2 = N3.frac (296566466446490060637376326303029461145049567698099165478239005692629533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_59541146a3160cfb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P06AtanH3 = N3.frac (560322856286968289114206166234491309109226856495) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c33e6912d43d8970
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-844306874986654804201 : Int) * (560322856286968289114206166234491309109226856495 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-473084439775246681178307396368840752847817931806140438447564950135495 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH3) = N3.frac (-473084439775246681178307396368840752847817931806140438447564950135495) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-473084439775246681178307396368840752847817931806140438447564950135495 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296566466446490060637376326303029461145049567698099165478239005692629533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH3)) = N3.frac (296566466446490060637376326303029461145049567698099165478239005692629533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296566466446490060637376326303029461145049567698099165478239005692629533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296566466446490060637376326303029461145049567698099165478239005692629533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH3)) = q11EdgeS005G003082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P06AtanDown ^ 2) 2 3 q11EdgeS005G003082P06AtanH3 q11EdgeS005G003082P06AtanH2 q11EdgeS005G003082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_12bf892c012e833d : q11EdgeS005G003082P06AtanH1 = N3.frac (37394031736150032233987718581160930478670986434689065011131327087752940769091210171998238440347) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P06AtanH1_exact : hsum (-q11EdgeS005G003082P06AtanDown ^ 2) 1 5 = q11EdgeS005G003082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G003082P06AtanDown = N3.frac (29056959149) (274877906944) := by simp only [q11EdgeS005G003082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29056959149 : Int) * (29056959149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (844306874986654804201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P06AtanDown ^ 2) = (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) := pow_two q11EdgeS005G003082P06AtanDown
  have hBridge8 : (q11EdgeS005G003082P06AtanDown ^ 2) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P06AtanDown ^ 2)) = N3.frac (-844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P06AtanH1 = N3.frac (37394031736150032233987718581160930478670986434689065011131327087752940769091210171998238440347) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_12bf892c012e833d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P06AtanH2 = N3.frac (296566466446490060637376326303029461145049567698099165478239005692629533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_59541146a3160cfb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-844306874986654804201 : Int) * (296566466446490060637376326303029461145049567698099165478239005692629533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-250393106511270640253157740644377937560149480257436900624548416316025650535252158270945068133 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH2) = N3.frac (-250393106511270640253157740644377937560149480257436900624548416316025650535252158270945068133) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-250393106511270640253157740644377937560149480257436900624548416316025650535252158270945068133 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37394031736150032233987718581160930478670986434689065011131327087752940769091210171998238440347 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH2)) = N3.frac (37394031736150032233987718581160930478670986434689065011131327087752940769091210171998238440347) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37394031736150032233987718581160930478670986434689065011131327087752940769091210171998238440347 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37394031736150032233987718581160930478670986434689065011131327087752940769091210171998238440347 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH2)) = q11EdgeS005G003082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P06AtanDown ^ 2) 1 4 q11EdgeS005G003082P06AtanH2 q11EdgeS005G003082P06AtanH1 q11EdgeS005G003082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_278e121d5c1becd1 : q11EdgeS005G003082P06AtanH0 = N3.frac (8501424928828378776837785124310314673065068984140300469058603557867158372621541952233615562467475470935629893247322093) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P06AtanH0_exact : hsum (-q11EdgeS005G003082P06AtanDown ^ 2) 0 6 = q11EdgeS005G003082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G003082P06AtanDown = N3.frac (29056959149) (274877906944) := by simp only [q11EdgeS005G003082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29056959149 : Int) * (29056959149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (844306874986654804201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P06AtanDown ^ 2) = (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) := pow_two q11EdgeS005G003082P06AtanDown
  have hBridge8 : (q11EdgeS005G003082P06AtanDown ^ 2) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P06AtanDown ^ 2)) = N3.frac (-844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P06AtanH0 = N3.frac (8501424928828378776837785124310314673065068984140300469058603557867158372621541952233615562467475470935629893247322093) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_278e121d5c1becd1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P06AtanH1 = N3.frac (37394031736150032233987718581160930478670986434689065011131327087752940769091210171998238440347) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_12bf892c012e833d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-844306874986654804201 : Int) * (37394031736150032233987718581160930478670986434689065011131327087752940769091210171998238440347 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-31572038078300627571394497377036691597512051619872824968948732489805748518322720800786473356039072526555480903497747 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH1) = N3.frac (-31572038078300627571394497377036691597512051619872824968948732489805748518322720800786473356039072526555480903497747) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-31572038078300627571394497377036691597512051619872824968948732489805748518322720800786473356039072526555480903497747 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8501424928828378776837785124310314673065068984140300469058603557867158372621541952233615562467475470935629893247322093 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH1)) = N3.frac (8501424928828378776837785124310314673065068984140300469058603557867158372621541952233615562467475470935629893247322093) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8501424928828378776837785124310314673065068984140300469058603557867158372621541952233615562467475470935629893247322093 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8501424928828378776837785124310314673065068984140300469058603557867158372621541952233615562467475470935629893247322093 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P06AtanDown ^ 2)) * q11EdgeS005G003082P06AtanH1)) = q11EdgeS005G003082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P06AtanDown ^ 2) 0 5 q11EdgeS005G003082P06AtanH1 q11EdgeS005G003082P06AtanH0 q11EdgeS005G003082P06AtanH1_exact hBridge33
theorem q11EdgeS005G003082P06AtanP0_exact : (q11EdgeS005G003082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G003082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5cce64d1eeeeb0c0 : q11EdgeS005G003082P06AtanP1 = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P06AtanP1_exact : (q11EdgeS005G003082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G003082P06AtanP1 = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5cce64d1eeeeb0c0
  have hBridge2 : q11EdgeS005G003082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P06AtanDown = N3.frac (29056959149) (274877906944) := by simp only [q11EdgeS005G003082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29056959149 : Int) * (29056959149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (844306874986654804201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P06AtanDown ^ 2) = (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) := pow_two q11EdgeS005G003082P06AtanDown
  have hBridge10 : (q11EdgeS005G003082P06AtanDown ^ 2) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (844306874986654804201 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (844306874986654804201 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P06AtanP0 * (q11EdgeS005G003082P06AtanDown ^ 2)) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (844306874986654804201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (844306874986654804201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P06AtanP0 * (q11EdgeS005G003082P06AtanDown ^ 2)) = q11EdgeS005G003082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P06AtanDown ^ 2) 0 q11EdgeS005G003082P06AtanP0 q11EdgeS005G003082P06AtanP1 q11EdgeS005G003082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_52bbdecab9ea4a2a : q11EdgeS005G003082P06AtanP2 = N3.frac (712854099149730743877544458000913647248401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P06AtanP2_exact : (q11EdgeS005G003082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G003082P06AtanP2 = N3.frac (712854099149730743877544458000913647248401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_52bbdecab9ea4a2a
  have hBridge2 : q11EdgeS005G003082P06AtanP1 = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5cce64d1eeeeb0c0
  have hBridge3 : q11EdgeS005G003082P06AtanDown = N3.frac (29056959149) (274877906944) := by simp only [q11EdgeS005G003082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29056959149 : Int) * (29056959149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (844306874986654804201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P06AtanDown ^ 2) = (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) := pow_two q11EdgeS005G003082P06AtanDown
  have hBridge10 : (q11EdgeS005G003082P06AtanDown ^ 2) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (844306874986654804201 : Int) * (844306874986654804201 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (712854099149730743877544458000913647248401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P06AtanP1 * (q11EdgeS005G003082P06AtanDown ^ 2)) = N3.frac (712854099149730743877544458000913647248401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (712854099149730743877544458000913647248401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (712854099149730743877544458000913647248401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P06AtanP1 * (q11EdgeS005G003082P06AtanDown ^ 2)) = q11EdgeS005G003082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P06AtanDown ^ 2) 1 q11EdgeS005G003082P06AtanP1 q11EdgeS005G003082P06AtanP2 q11EdgeS005G003082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_23d992cfd1d94d19 : q11EdgeS005G003082P06AtanP3 = N3.frac (601867616774536143925402027813144397381800272313453871065332601) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P06AtanP3_exact : (q11EdgeS005G003082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G003082P06AtanP3 = N3.frac (601867616774536143925402027813144397381800272313453871065332601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_23d992cfd1d94d19
  have hBridge2 : q11EdgeS005G003082P06AtanP2 = N3.frac (712854099149730743877544458000913647248401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_52bbdecab9ea4a2a
  have hBridge3 : q11EdgeS005G003082P06AtanDown = N3.frac (29056959149) (274877906944) := by simp only [q11EdgeS005G003082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29056959149 : Int) * (29056959149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (844306874986654804201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P06AtanDown ^ 2) = (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) := pow_two q11EdgeS005G003082P06AtanDown
  have hBridge10 : (q11EdgeS005G003082P06AtanDown ^ 2) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (712854099149730743877544458000913647248401 : Int) * (844306874986654804201 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (601867616774536143925402027813144397381800272313453871065332601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P06AtanP2 * (q11EdgeS005G003082P06AtanDown ^ 2)) = N3.frac (601867616774536143925402027813144397381800272313453871065332601) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (601867616774536143925402027813144397381800272313453871065332601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (601867616774536143925402027813144397381800272313453871065332601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P06AtanP2 * (q11EdgeS005G003082P06AtanDown ^ 2)) = q11EdgeS005G003082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P06AtanDown ^ 2) 2 q11EdgeS005G003082P06AtanP2 q11EdgeS005G003082P06AtanP3 q11EdgeS005G003082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7240f705b0d6662b : q11EdgeS005G003082P06AtanP4 = N3.frac (508160966674574150061272737543492095566227914022201270742689328574610510718597056801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P06AtanP4_exact : (q11EdgeS005G003082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G003082P06AtanP4 = N3.frac (508160966674574150061272737543492095566227914022201270742689328574610510718597056801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7240f705b0d6662b
  have hBridge2 : q11EdgeS005G003082P06AtanP3 = N3.frac (601867616774536143925402027813144397381800272313453871065332601) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_23d992cfd1d94d19
  have hBridge3 : q11EdgeS005G003082P06AtanDown = N3.frac (29056959149) (274877906944) := by simp only [q11EdgeS005G003082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29056959149 : Int) * (29056959149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (844306874986654804201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P06AtanDown ^ 2) = (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) := pow_two q11EdgeS005G003082P06AtanDown
  have hBridge10 : (q11EdgeS005G003082P06AtanDown ^ 2) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (601867616774536143925402027813144397381800272313453871065332601 : Int) * (844306874986654804201 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (508160966674574150061272737543492095566227914022201270742689328574610510718597056801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P06AtanP3 * (q11EdgeS005G003082P06AtanDown ^ 2)) = N3.frac (508160966674574150061272737543492095566227914022201270742689328574610510718597056801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (508160966674574150061272737543492095566227914022201270742689328574610510718597056801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (508160966674574150061272737543492095566227914022201270742689328574610510718597056801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P06AtanP3 * (q11EdgeS005G003082P06AtanDown ^ 2)) = q11EdgeS005G003082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P06AtanDown ^ 2) 3 q11EdgeS005G003082P06AtanP3 q11EdgeS005G003082P06AtanP4 q11EdgeS005G003082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_523a60a1db6ebc99 : q11EdgeS005G003082P06AtanP5 = N3.frac (429043797763207334996332937610529295265064605332313304237303342513629805409316662566146740961405530421001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P06AtanP5_exact : (q11EdgeS005G003082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G003082P06AtanP5 = N3.frac (429043797763207334996332937610529295265064605332313304237303342513629805409316662566146740961405530421001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_523a60a1db6ebc99
  have hBridge2 : q11EdgeS005G003082P06AtanP4 = N3.frac (508160966674574150061272737543492095566227914022201270742689328574610510718597056801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7240f705b0d6662b
  have hBridge3 : q11EdgeS005G003082P06AtanDown = N3.frac (29056959149) (274877906944) := by simp only [q11EdgeS005G003082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29056959149 : Int) * (29056959149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (844306874986654804201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P06AtanDown ^ 2) = (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) := pow_two q11EdgeS005G003082P06AtanDown
  have hBridge10 : (q11EdgeS005G003082P06AtanDown ^ 2) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (508160966674574150061272737543492095566227914022201270742689328574610510718597056801 : Int) * (844306874986654804201 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (429043797763207334996332937610529295265064605332313304237303342513629805409316662566146740961405530421001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P06AtanP4 * (q11EdgeS005G003082P06AtanDown ^ 2)) = N3.frac (429043797763207334996332937610529295265064605332313304237303342513629805409316662566146740961405530421001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (429043797763207334996332937610529295265064605332313304237303342513629805409316662566146740961405530421001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (429043797763207334996332937610529295265064605332313304237303342513629805409316662566146740961405530421001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P06AtanP4 * (q11EdgeS005G003082P06AtanDown ^ 2)) = q11EdgeS005G003082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P06AtanDown ^ 2) 4 q11EdgeS005G003082P06AtanP4 q11EdgeS005G003082P06AtanP5 q11EdgeS005G003082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ad336e08183102b3 : q11EdgeS005G003082P06AtanP6 = N3.frac (362244628121859901500335438889756908381793628951896011658977463038077956446396696677263235451820356950377098376165290753425201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P06AtanP6_exact : (q11EdgeS005G003082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G003082P06AtanP6 = N3.frac (362244628121859901500335438889756908381793628951896011658977463038077956446396696677263235451820356950377098376165290753425201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ad336e08183102b3
  have hBridge2 : q11EdgeS005G003082P06AtanP5 = N3.frac (429043797763207334996332937610529295265064605332313304237303342513629805409316662566146740961405530421001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_523a60a1db6ebc99
  have hBridge3 : q11EdgeS005G003082P06AtanDown = N3.frac (29056959149) (274877906944) := by simp only [q11EdgeS005G003082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29056959149 : Int) * (29056959149 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (844306874986654804201 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P06AtanDown ^ 2) = (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanDown) := pow_two q11EdgeS005G003082P06AtanDown
  have hBridge10 : (q11EdgeS005G003082P06AtanDown ^ 2) = N3.frac (844306874986654804201) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (429043797763207334996332937610529295265064605332313304237303342513629805409316662566146740961405530421001 : Int) * (844306874986654804201 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (362244628121859901500335438889756908381793628951896011658977463038077956446396696677263235451820356950377098376165290753425201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P06AtanP5 * (q11EdgeS005G003082P06AtanDown ^ 2)) = N3.frac (362244628121859901500335438889756908381793628951896011658977463038077956446396696677263235451820356950377098376165290753425201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (362244628121859901500335438889756908381793628951896011658977463038077956446396696677263235451820356950377098376165290753425201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (362244628121859901500335438889756908381793628951896011658977463038077956446396696677263235451820356950377098376165290753425201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P06AtanP5 * (q11EdgeS005G003082P06AtanDown ^ 2)) = q11EdgeS005G003082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P06AtanDown ^ 2) 5 q11EdgeS005G003082P06AtanP5 q11EdgeS005G003082P06AtanP6 q11EdgeS005G003082P06AtanP5_exact hBridge19
def q11EdgeS005G003082P06AtanSeries : QI := ⟨((242641403711724414923937720371657880077013589413251391735594229065957787203046767112278476405603562634648476856165587173612778190732305858577226166464891 : Rat) / (45045 * 2 ^ 494)), ((242641403713892747036048720911964663822155043326390452211773084238833405253988529487275575636465718779286798334849682611484944256157983396556505695620741 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G003082P06AtanShifted : QI := ⟨((76966172906272653202577334044728912994194585124789706044251165110709386452217070752078328983018824971568725587354496679002675918676678643649031524486803900733638871691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((76966172906479441467492686798196767226920892800372022976480332353045747953053715090673592709273042482844562974876691680756158155479696571694862061132742677256773530997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G003082P06AtanPositive : QI := ⟨((76966172906272653202577334044728912994194585124789706044251165110709386452217070752078328983018824971568725587354496679002675918676678643649031524486803900733638871691 : Rat) / (4295825958251953125 * 2 ^ 494)), ((76966172906479441467492686798196767226920892800372022976480332353045747953053715090673592709273042482844562974876691680756158155479696571694862061132742677256773530997 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G003082P06AtanValue : QI := ⟨((96288670739 : Rat) / 274877906944), ((192577341479 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_89a1cf5b9b7303b2 : q11EdgeS005G003082P06AtanSeries.lo = N3.frac (242641403711724414923937720371657880077013589413251391735594229065957787203046767112278476405603562634648476856165587173612778190732305858577226166464891) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5d7e64b67489075 : q11EdgeS005G003082P06AtanSeries.hi = N3.frac (242641403713892747036048720911964663822155043326390452211773084238833405253988529487275575636465718779286798334849682611484944256157983396556505695620741) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P06AtanSeries_exact : atser q11EdgeS005G003082P06AtanRatio = q11EdgeS005G003082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G003082P06AtanRatio q11EdgeS005G003082P06AtanDown q11EdgeS005G003082P06AtanUp q11EdgeS005G003082P06AtanH0 q11EdgeS005G003082P06AtanP6 q11EdgeS005G003082P06AtanSeries
    q11EdgeS005G003082P06AtanDown_exact q11EdgeS005G003082P06AtanUp_exact q11EdgeS005G003082P06AtanH0_exact q11EdgeS005G003082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P06AtanDown = N3.frac (29056959149) (274877906944) := by simp only [q11EdgeS005G003082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P06AtanUp = N3.frac (116227836597) (1099511627776) := by simp only [q11EdgeS005G003082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P06AtanH0 = N3.frac (8501424928828378776837785124310314673065068984140300469058603557867158372621541952233615562467475470935629893247322093) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_278e121d5c1becd1
  have hBridge7 : q11EdgeS005G003082P06AtanP6 = N3.frac (362244628121859901500335438889756908381793628951896011658977463038077956446396696677263235451820356950377098376165290753425201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ad336e08183102b3
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (29056959149 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G003082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (29056959149 : Int) * (8501424928828378776837785124310314673065068984140300469058603557867158372621541952233615562467475470935629893247322093 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (247025556865256434550474109756724700254587000091031639614021382067932078401977464543441876703188092400136134616670669009946178857 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanH0) = N3.frac (247025556865256434550474109756724700254587000091031639614021382067932078401977464543441876703188092400136134616670669009946178857) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29056959149 : Int) * (362244628121859901500335438889756908381793628951896011658977463038077956446396696677263235451820356950377098376165290753425201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (10525727361281579751796410657616652401390313171803706096870935862609088611940350023599781869643112669593705567661389088693983497284113949 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanP6) = N3.frac (10525727361281579751796410657616652401390313171803706096870935862609088611940350023599781869643112669593705567661389088693983497284113949) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (10525727361281579751796410657616652401390313171803706096870935862609088611940350023599781869643112669593705567661389088693983497284113949 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (10525727361281579751796410657616652401390313171803706096870935862609088611940350023599781869643112669593705567661389088693983497284113949 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanP6) / (13 : Rat)) = N3.frac (10525727361281579751796410657616652401390313171803706096870935862609088611940350023599781869643112669593705567661389088693983497284113949) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((247025556865256434550474109756724700254587000091031639614021382067932078401977464543441876703188092400136134616670669009946178857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (10525727361281579751796410657616652401390313171803706096870935862609088611940350023599781869643112669593705567661389088693983497284113949 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (242641403711724414923937720371657880077013589413251391735594229065957787203046767112278476405603562634648476856165587173612778190732305858577226166464891 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanH0) - ((q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanP6) / (13 : Rat))) = N3.frac (242641403711724414923937720371657880077013589413251391735594229065957787203046767112278476405603562634648476856165587173612778190732305858577226166464891) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((247025556865256434550474109756724700254587000091031639614021382067932078401977464543441876703188092400136134616670669009946178857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (10525727361281579751796410657616652401390313171803706096870935862609088611940350023599781869643112669593705567661389088693983497284113949 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (242641403711797358214551401719337829202870872814393026605874828749209102788574648096359223031267109123005103626965871553196671617116955164213405076131461 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanH0) + ((q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanP6) / (13 : Rat))) = N3.frac (242641403711797358214551401719337829202870872814393026605874828749209102788574648096359223031267109123005103626965871553196671617116955164213405076131461) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((116227836597 : Int) * 274877906944 - (29056959149 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G003082P06AtanUp - q11EdgeS005G003082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((242641403711797358214551401719337829202870872814393026605874828749209102788574648096359223031267109123005103626965871553196671617116955164213405076131461 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (242641403713892747036048720911964663822155043326390452211773084238833405253988529487275575636465718779286798334849682611484944256157983396556505695620741 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanH0) + ((q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P06AtanUp - q11EdgeS005G003082P06AtanDown)) = N3.frac (242641403713892747036048720911964663822155043326390452211773084238833405253988529487275575636465718779286798334849682611484944256157983396556505695620741) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G003082P06AtanSeries.lo = N3.frac (242641403711724414923937720371657880077013589413251391735594229065957787203046767112278476405603562634648476856165587173612778190732305858577226166464891) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_89a1cf5b9b7303b2
  have hBridge52 : q11EdgeS005G003082P06AtanSeries.hi = N3.frac (242641403713892747036048720911964663822155043326390452211773084238833405253988529487275575636465718779286798334849682611484944256157983396556505695620741) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d5d7e64b67489075
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (242641403711724414923937720371657880077013589413251391735594229065957787203046767112278476405603562634648476856165587173612778190732305858577226166464891 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (242641403711724414923937720371657880077013589413251391735594229065957787203046767112278476405603562634648476856165587173612778190732305858577226166464891 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanH0) - ((q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanP6) / (13 : Rat))) = q11EdgeS005G003082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (242641403713892747036048720911964663822155043326390452211773084238833405253988529487275575636465718779286798334849682611484944256157983396556505695620741 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (242641403713892747036048720911964663822155043326390452211773084238833405253988529487275575636465718779286798334849682611484944256157983396556505695620741 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanH0) + ((q11EdgeS005G003082P06AtanDown * q11EdgeS005G003082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P06AtanUp - q11EdgeS005G003082P06AtanDown)) = q11EdgeS005G003082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_36ad2639e57d3222 : q11EdgeS005G003082P06AtanShifted.lo = N3.frac (76966172906272653202577334044728912994194585124789706044251165110709386452217070752078328983018824971568725587354496679002675918676678643649031524486803900733638871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f4fa08da1dac5e30 : q11EdgeS005G003082P06AtanShifted.hi = N3.frac (76966172906479441467492686798196767226920892800372022976480332353045747953053715090673592709273042482844562974876691680756158155479696571694862061132742677256773530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P06AtanShifted_exact : atanS q11EdgeS005G003082P06AtanReduced = q11EdgeS005G003082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G003082P06AtanReduced q11EdgeS005G003082P06AtanRatio q11EdgeS005G003082P06AtanIndex q11EdgeS005G003082P06AtanSeries q11EdgeS005G003082P06AtanShifted
    q11EdgeS005G003082P06AtanIndex_exact q11EdgeS005G003082P06AtanRatio_exact q11EdgeS005G003082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P06AtanSeries.lo = N3.frac (242641403711724414923937720371657880077013589413251391735594229065957787203046767112278476405603562634648476856165587173612778190732305858577226166464891) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_89a1cf5b9b7303b2
  have hBridge9 : q11EdgeS005G003082P06AtanSeries.hi = N3.frac (242641403713892747036048720911964663822155043326390452211773084238833405253988529487275575636465718779286798334849682611484944256157983396556505695620741) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d5d7e64b67489075
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (242641403711724414923937720371657880077013589413251391735594229065957787203046767112278476405603562634648476856165587173612778190732305858577226166464891 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (76966172906272653202577334044728912994194585124789706044251165110709386452217070752078328983018824971568725587354496679002675918676678643649031524486803900733638871691 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G003082P06AtanSeries.lo) = N3.frac (76966172906272653202577334044728912994194585124789706044251165110709386452217070752078328983018824971568725587354496679002675918676678643649031524486803900733638871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (242641403713892747036048720911964663822155043326390452211773084238833405253988529487275575636465718779286798334849682611484944256157983396556505695620741 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (76966172906479441467492686798196767226920892800372022976480332353045747953053715090673592709273042482844562974876691680756158155479696571694862061132742677256773530997 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G003082P06AtanSeries.hi) = N3.frac (76966172906479441467492686798196767226920892800372022976480332353045747953053715090673592709273042482844562974876691680756158155479696571694862061132742677256773530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G003082P06AtanShifted.lo = N3.frac (76966172906272653202577334044728912994194585124789706044251165110709386452217070752078328983018824971568725587354496679002675918676678643649031524486803900733638871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36ad2639e57d3222
  have hBridge21 : q11EdgeS005G003082P06AtanShifted.hi = N3.frac (76966172906479441467492686798196767226920892800372022976480332353045747953053715090673592709273042482844562974876691680756158155479696571694862061132742677256773530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f4fa08da1dac5e30
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (76966172906272653202577334044728912994194585124789706044251165110709386452217070752078328983018824971568725587354496679002675918676678643649031524486803900733638871691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (76966172906272653202577334044728912994194585124789706044251165110709386452217070752078328983018824971568725587354496679002675918676678643649031524486803900733638871691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G003082P06AtanSeries.lo) = q11EdgeS005G003082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (76966172906479441467492686798196767226920892800372022976480332353045747953053715090673592709273042482844562974876691680756158155479696571694862061132742677256773530997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (76966172906479441467492686798196767226920892800372022976480332353045747953053715090673592709273042482844562974876691680756158155479696571694862061132742677256773530997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G003082P06AtanSeries.hi) = q11EdgeS005G003082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G003082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b6dc7d56e7f2003a : q11EdgeS005G003082P06AtanPositive.lo = N3.frac (76966172906272653202577334044728912994194585124789706044251165110709386452217070752078328983018824971568725587354496679002675918676678643649031524486803900733638871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8efcc65f84e71099 : q11EdgeS005G003082P06AtanPositive.hi = N3.frac (76966172906479441467492686798196767226920892800372022976480332353045747953053715090673592709273042482844562974876691680756158155479696571694862061132742677256773530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G003082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P06AtanPositive_exact : atanP q11EdgeS005G003082P06AtanMagnitude = q11EdgeS005G003082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082P06AtanMagnitude q11EdgeS005G003082P06AtanReduced q11EdgeS005G003082P06AtanShifted q11EdgeS005G003082P06AtanPositive
    q11EdgeS005G003082P06AtanReduced_exact q11EdgeS005G003082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P06AtanMagnitude = N3.frac (3348180630185948282649) (9163955391050000000000) := by simp only [q11EdgeS005G003082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (3348180630185948282649 : Int) * 1 ≤ (1 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G003082P06AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P06AtanShifted.lo = N3.frac (76966172906272653202577334044728912994194585124789706044251165110709386452217070752078328983018824971568725587354496679002675918676678643649031524486803900733638871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36ad2639e57d3222
  have hBridge10 : q11EdgeS005G003082P06AtanShifted.hi = N3.frac (76966172906479441467492686798196767226920892800372022976480332353045747953053715090673592709273042482844562974876691680756158155479696571694862061132742677256773530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f4fa08da1dac5e30
  have hBridge11 : q11EdgeS005G003082P06AtanPositive.lo = N3.frac (76966172906272653202577334044728912994194585124789706044251165110709386452217070752078328983018824971568725587354496679002675918676678643649031524486803900733638871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b6dc7d56e7f2003a
  have hBridge12 : q11EdgeS005G003082P06AtanPositive.hi = N3.frac (76966172906479441467492686798196767226920892800372022976480332353045747953053715090673592709273042482844562974876691680756158155479696571694862061132742677256773530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8efcc65f84e71099
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (76966172906272653202577334044728912994194585124789706044251165110709386452217070752078328983018824971568725587354496679002675918676678643649031524486803900733638871691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (76966172906272653202577334044728912994194585124789706044251165110709386452217070752078328983018824971568725587354496679002675918676678643649031524486803900733638871691 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G003082P06AtanShifted.lo = q11EdgeS005G003082P06AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (76966172906479441467492686798196767226920892800372022976480332353045747953053715090673592709273042482844562974876691680756158155479696571694862061132742677256773530997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (76966172906479441467492686798196767226920892800372022976480332353045747953053715090673592709273042482844562974876691680756158155479696571694862061132742677256773530997 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G003082P06AtanShifted.hi = q11EdgeS005G003082P06AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G003082P06AtanValue_exact : atanI q11EdgeS005G003082P06AtanArgument = q11EdgeS005G003082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G003082P06AtanArgument q11EdgeS005G003082P06AtanMagnitude q11EdgeS005G003082P06AtanPositive q11EdgeS005G003082P06AtanValue
    q11EdgeS005G003082P06AtanMagnitude_exact q11EdgeS005G003082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P06AtanArgument = N3.frac (3348180630185948282649) (9163955391050000000000) := by simp only [q11EdgeS005G003082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9163955391050000000000 ≤ (3348180630185948282649 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G003082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P06AtanPositive.lo = N3.frac (76966172906272653202577334044728912994194585124789706044251165110709386452217070752078328983018824971568725587354496679002675918676678643649031524486803900733638871691) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b6dc7d56e7f2003a
  have hBridge10 : q11EdgeS005G003082P06AtanPositive.hi = N3.frac (76966172906479441467492686798196767226920892800372022976480332353045747953053715090673592709273042482844562974876691680756158155479696571694862061132742677256773530997) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8efcc65f84e71099
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (385154682956 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (76966172906272653202577334044728912994194585124789706044251165110709386452217070752078328983018824971568725587354496679002675918676678643649031524486803900733638871691 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34716800026927497175838438215454230071330613581036488191053780266368194381109719445349606883768210537243240466475105561728331654463305284695503159349596412719415689216 rfl
  have hInt13 : (76966172906272653202577334044728912994194585124789706044251165110709386452217070752078328983018824971568725587354496679002675918676678643649031524486803900733638871691 : Int) * 1099511627776 < ((385154682956 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 185000642862109799796949135559597607807490641632000426637775477931014414955040815489524125010755220464154265959093271513780190321276602233463623368650403587280584310783 rfl
  have hBridge14 : (rdn q11EdgeS005G003082P06AtanPositive.lo) = N3.frac (385154682956) 1099511627776 := root129_rdn_cert (385154682956 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((385154682958 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (76966172906479441467492686798196767226920892800372022976480332353045747953053715090673592709273042482844562974876691680756158155479696571694862061132742677256773530997 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42365458899944417021734900755196474870225577204817924248414417167062787643412505408257837997304380027853671747369156949807546013705373843960140185939279388302662172671 rfl
  have hInt17 : (76966172906479441467492686798196767226920892800372022976480332353045747953053715090673592709273042482844562974876691680756158155479696571694862061132742677256773530997 : Int) * 1099511627776 ≤ (385154682958 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 177351983989092879951052673019855363008595678008218990580414841030319821692738029526615893897219050973543834678199220125700975962034533674198986342060720611697337827328 rfl
  have hBridge18 : (rup q11EdgeS005G003082P06AtanPositive.hi) = N3.frac (385154682958) 1099511627776 := root129_rup_cert (385154682958 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G003082P06AtanValue.lo = N3.frac (96288670739) (274877906944) := by simp only [q11EdgeS005G003082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G003082P06AtanValue.hi = N3.frac (192577341479) (549755813888) := by simp only [q11EdgeS005G003082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (385154682956 : Int) * 274877906944 = (96288670739 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G003082P06AtanPositive.lo) = q11EdgeS005G003082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (385154682958 : Int) * 549755813888 = (192577341479 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G003082P06AtanPositive.hi) = q11EdgeS005G003082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G003082P06 : EV := ⟨⟨((3708643451 : Rat) / 68719476736), ((29669147661 : Rat) / 549755813888)⟩, ⟨((190718875435 : Rat) / 1099511627776), ((95359437843 : Rat) / 549755813888)⟩, ⟨((96288670739 : Rat) / 274877906944), ((192577341479 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G003082P06AtU_exact : edge q11EdgeS005G003082P06U q11EdgeS005G003082Y = q11EdgeS005G003082P06 := by
  refine q11Edge082_exact q11EdgeS005G003082P06U q11EdgeS005G003082Y q11EdgeS005G003082P06LogArgument q11EdgeS005G003082P06AtanArgument q11EdgeS005G003082P06LogValue q11EdgeS005G003082P06AtanValue q11EdgeS005G003082P06
    q11EdgeS005G003082P06LogArgument_exact q11EdgeS005G003082P06AtanArgument_exact q11EdgeS005G003082P06LogValue_exact q11EdgeS005G003082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P06U = N3.frac (3348180630185948282649) (8202764188675058005000) := by simp only [q11EdgeS005G003082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 8202764188675058005000 ≤ (3348180630185948282649 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G003082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1640552837735011601 ≤ (1832791078210000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G003082P06LogValue.lo = N3.frac (190718875435) (549755813888) := by simp only [q11EdgeS005G003082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G003082P06LogValue.hi = N3.frac (95359437843) (274877906944) := by simp only [q11EdgeS005G003082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (190718875435 : Int) * (1099511627776 : Int) = (190718875435 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P06LogValue.lo) = N3.frac (190718875435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (95359437843 : Int) * (549755813888 : Int) = (95359437843 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P06LogValue.hi) = N3.frac (95359437843) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G003082P06AtanValue.lo = N3.frac (96288670739) (274877906944) := by simp only [q11EdgeS005G003082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G003082P06AtanValue.hi = N3.frac (192577341479) (549755813888) := by simp only [q11EdgeS005G003082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((190718875435 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-908792752341 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P06LogValue.lo) - (1 : Rat)) = N3.frac (-908792752341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (9019034605352793011808769146880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3348180630185948282649 : Int) * (-908792752341 : Int) * (9019034605352793011808769146880000 : Int) = (-3042802290241511806411666924431309 : Int) * 8202764188675058005000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P06LogValue.lo) - (1 : Rat))) = N3.frac (-3042802290241511806411666924431309) (9019034605352793011808769146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3523060392715934770237800448 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1832791078210000000 : Int) * (96288670739 : Int) * (3523060392715934770237800448 : Int) = (1378726692680777246071796875 : Int) * 1640552837735011601 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G003082Y * q11EdgeS005G003082P06AtanValue.lo) = N3.frac (1378726692680777246071796875) (3523060392715934770237800448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9019034605352793011808769146880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3523060392715934770237800448 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9019034605352793011808769146880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-3042802290241511806411666924431309 : Int) * 3523060392715934770237800448 + (1378726692680777246071796875 : Int) * 9019034605352793011808769146880000) * (9019034605352793011808769146880000 : Int) = (486738043021277943532133075568691 : Int) * 9019034605352793011808769146880000 * 3523060392715934770237800448 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P06AtanValue.lo)) = N3.frac (486738043021277943532133075568691) (9019034605352793011808769146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((95359437843 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-454396376045 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P06LogValue.hi) - (1 : Rat)) = N3.frac (-454396376045) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (901903460535279301180876914688000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (3348180630185948282649 : Int) * (-454396376045 : Int) * (901903460535279301180876914688000 : Int) = (-304280228940111846823499390548641 : Int) * 8202764188675058005000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P06LogValue.hi) - (1 : Rat))) = N3.frac (-304280228940111846823499390548641) (901903460535279301180876914688000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1832791078210000000 : Int) * (192577341479 : Int) * (7046120785431869540475600896 : Int) = (2757453385375873172442109375 : Int) * 1640552837735011601 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G003082Y * q11EdgeS005G003082P06AtanValue.hi) = N3.frac (2757453385375873172442109375) (7046120785431869540475600896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (901903460535279301180876914688000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (7046120785431869540475600896 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (901903460535279301180876914688000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-304280228940111846823499390548641 : Int) * 7046120785431869540475600896 + (2757453385375873172442109375 : Int) * 901903460535279301180876914688000) * (901903460535279301180876914688000 : Int) = (48673804387999919249090609451359 : Int) * 901903460535279301180876914688000 * 7046120785431869540475600896 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P06AtanValue.hi)) = N3.frac (48673804387999919249090609451359) (901903460535279301180876914688000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9019034605352793011808769146880000 : Nat) := by decide +kernel
  have hInt79 : (59338295216 : Int) * 9019034605352793011808769146880000 ≤ (486738043021277943532133075568691 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (486738043021277943532133075568691 : Int) * 1099511627776 < ((59338295216 : Int)+1) * 9019034605352793011808769146880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P06AtanValue.lo))) = N3.frac (59338295216) 1099511627776 := root129_rdn_cert (59338295216 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (901903460535279301180876914688000 : Nat) := by decide +kernel
  have hInt83 : ((59338295322 : Int)-1) * 901903460535279301180876914688000 < (48673804387999919249090609451359 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (48673804387999919249090609451359 : Int) * 1099511627776 ≤ (59338295322 : Int) * 901903460535279301180876914688000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P06AtanValue.hi))) = N3.frac (59338295322) 1099511627776 := root129_rup_cert (59338295322 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G003082P06.g.lo = N3.frac (3708643451) (68719476736) := by simp only [q11EdgeS005G003082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (59338295216 : Int) * 68719476736 = (3708643451 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P06AtanValue.lo))) = q11EdgeS005G003082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G003082P06.g.hi = N3.frac (29669147661) (549755813888) := by simp only [q11EdgeS005G003082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (59338295322 : Int) * 549755813888 = (29669147661 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P06AtanValue.hi))) = q11EdgeS005G003082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G003082P06.l.lo = N3.frac (190718875435) (1099511627776) := by simp only [q11EdgeS005G003082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (190718875435 : Int) * 1099511627776 = (190718875435 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P06LogValue.lo) = q11EdgeS005G003082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G003082P06.l.hi = N3.frac (95359437843) (549755813888) := by simp only [q11EdgeS005G003082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (95359437843 : Int) * 549755813888 = (95359437843 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P06LogValue.hi) = q11EdgeS005G003082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G003082P06.a.lo = N3.frac (96288670739) (274877906944) := by simp only [q11EdgeS005G003082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (96288670739 : Int) * 274877906944 = (96288670739 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G003082P06AtanValue.lo = q11EdgeS005G003082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G003082P06.a.hi = N3.frac (192577341479) (549755813888) := by simp only [q11EdgeS005G003082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (192577341479 : Int) * 549755813888 = (192577341479 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G003082P06AtanValue.hi = q11EdgeS005G003082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G003082P06_exact : edge (q11EdgeS005G003082X - pinnedEdge 6) q11EdgeS005G003082Y = q11EdgeS005G003082P06 := by
  rw [q11EdgeS005G003082P06U_exact]
  exact q11EdgeS005G003082P06AtU_exact

end Li2Lean.P0.Q11Data
end
