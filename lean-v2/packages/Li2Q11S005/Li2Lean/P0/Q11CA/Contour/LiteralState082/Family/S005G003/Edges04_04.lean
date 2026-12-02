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

def q11EdgeS005G003082P04U : Rat := ((5398871677354712783899 : Rat) / 8202764188675058005000)
def q11EdgeS005G003082P04LogArgument : Rat := ((113125893797697248354152586616307378673642201 : Rat) / 67285340335009982600929153190114580025000000)
def q11EdgeS005G003082P04AtanArgument : Rat := ((5398871677354712783899 : Rat) / 9163955391050000000000)
theorem q11EdgeS005G003082P04U_exact : q11EdgeS005G003082X - pinnedEdge 4 = q11EdgeS005G003082P04U := by
  have hBridge1 : q11EdgeS005G003082X = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11550944818861006287649 : Int) * 32 - (24 : Int) * 8202764188675058005000) * (8202764188675058005000 : Int) = (5398871677354712783899 : Int) * 8202764188675058005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082X - pinnedEdge 4) = N3.frac (5398871677354712783899) (8202764188675058005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G003082P04U = N3.frac (5398871677354712783899) (8202764188675058005000) := by simp only [q11EdgeS005G003082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5398871677354712783899 : Int) * 8202764188675058005000 = (5398871677354712783899 : Int) * 8202764188675058005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G003082X - pinnedEdge 4) = q11EdgeS005G003082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G003082P04LogArgument_exact : q11EdgeS005G003082P04U ^ 2 + q11EdgeS005G003082Y ^ 2 = q11EdgeS005G003082P04LogArgument := by
  have hBridge1 : q11EdgeS005G003082P04U = N3.frac (5398871677354712783899) (8202764188675058005000) := by simp only [q11EdgeS005G003082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5398871677354712783899 : Int) * (5398871677354712783899 : Int) * (67285340335009982600929153190114580025000000 : Int) = (29147815388542889934050086616307378673642201 : Int) * 8202764188675058005000 * 8202764188675058005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P04U * q11EdgeS005G003082P04U) = N3.frac (29147815388542889934050086616307378673642201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P04U ^ 2) = (q11EdgeS005G003082P04U * q11EdgeS005G003082P04U) := pow_two q11EdgeS005G003082P04U
  have hBridge8 : (q11EdgeS005G003082P04U ^ 2) = N3.frac (29147815388542889934050086616307378673642201) (67285340335009982600929153190114580025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((29147815388542889934050086616307378673642201 : Int) * 2691413613400399304037166127604583201 + (3359123136366174336804100000000000000 : Int) * 67285340335009982600929153190114580025000000) * (67285340335009982600929153190114580025000000 : Int) = (113125893797697248354152586616307378673642201 : Int) * 67285340335009982600929153190114580025000000 * 2691413613400399304037166127604583201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G003082P04U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = N3.frac (113125893797697248354152586616307378673642201) (67285340335009982600929153190114580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082P04LogArgument = N3.frac (113125893797697248354152586616307378673642201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (113125893797697248354152586616307378673642201 : Int) * 67285340335009982600929153190114580025000000 = (113125893797697248354152586616307378673642201 : Int) * 67285340335009982600929153190114580025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G003082P04U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = q11EdgeS005G003082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G003082P04AtanArgument_exact : q11EdgeS005G003082P04U / q11EdgeS005G003082Y = q11EdgeS005G003082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G003082P04U = N3.frac (5398871677354712783899) (8202764188675058005000) := by simp only [q11EdgeS005G003082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1832791078210000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (5398871677354712783899 : Int) * 1640552837735011601 * (9163955391050000000000 : Int) = (5398871677354712783899 : Int) * 8202764188675058005000 * (1832791078210000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P04U / q11EdgeS005G003082Y) = N3.frac (5398871677354712783899) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G003082P04AtanArgument = N3.frac (5398871677354712783899) (9163955391050000000000) := by simp only [q11EdgeS005G003082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5398871677354712783899 : Int) * 9163955391050000000000 = (5398871677354712783899 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P04U / q11EdgeS005G003082Y) = q11EdgeS005G003082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G003082P04LogK : Int := 1
def q11EdgeS005G003082P04LogDown : Rat := ((924296696827 : Rat) / 1099511627776)
def q11EdgeS005G003082P04LogUp : Rat := ((231074174207 : Rat) / 274877906944)
def q11EdgeS005G003082P04LogY : Rat := ((-175214930949 : Rat) / 2023808324603)
theorem q11EdgeS005G003082P04LogK_exact : logRed q11EdgeS005G003082P04LogArgument = q11EdgeS005G003082P04LogK := by
  have hBridge1 : q11EdgeS005G003082P04LogArgument = N3.frac (113125893797697248354152586616307378673642201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (67285340335009982600929153190114580025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-14112447935782913102447819797595921775802199 : Int) * 113125893797697248354152586616307378673642201 + (23727059690269941873854540350559243524461755 : Int) * 67285340335009982600929153190114580025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G003082P04LogArgument.num = (113125893797697248354152586616307378673642201 : Int) ∧ q11EdgeS005G003082P04LogArgument.den = (67285340335009982600929153190114580025000000 : Nat) := N3.canonical hInt2 (-14112447935782913102447819797595921775802199) (23727059690269941873854540350559243524461755) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 113125893797697248354152586616307378673642201 := by decide +kernel
  have hInt6 : (113125893797697248354152586616307378673642201 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 113125893797697248354152586616307378673642201 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (113125893797697248354152586616307378673642201 : Int) * 1 * (134570680670019965201858306380229160050000000 : Int) = (113125893797697248354152586616307378673642201 : Int) * 67285340335009982600929153190114580025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P04LogArgument / pow2z (1 : Int)) = N3.frac (113125893797697248354152586616307378673642201) (134570680670019965201858306380229160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (113125893797697248354152586616307378673642201 : Int) * 3 ≤ (4 : Int) * 134570680670019965201858306380229160050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G003082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (134570680670019965201858306380229160050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 134570680670019965201858306380229160050000000 ≤ (113125893797697248354152586616307378673642201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G003082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 145 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G003082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G003082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 113125893797697248354152586616307378673642201 : Int) - (Nat.log2 67285340335009982600929153190114580025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G003082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G003082P04LogDown_exact : rdn (q11EdgeS005G003082P04LogArgument / pow2z q11EdgeS005G003082P04LogK) = q11EdgeS005G003082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G003082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P04LogArgument = N3.frac (113125893797697248354152586616307378673642201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (134570680670019965201858306380229160050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (113125893797697248354152586616307378673642201 : Int) * 1 * (134570680670019965201858306380229160050000000 : Int) = (113125893797697248354152586616307378673642201 : Int) * 67285340335009982600929153190114580025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P04LogArgument / pow2z q11EdgeS005G003082P04LogK) = N3.frac (113125893797697248354152586616307378673642201) (134570680670019965201858306380229160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (134570680670019965201858306380229160050000000 : Nat) := by decide +kernel
  have hInt17 : (924296696827 : Int) * 134570680670019965201858306380229160050000000 ≤ (113125893797697248354152586616307378673642201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (113125893797697248354152586616307378673642201 : Int) * 1099511627776 < ((924296696827 : Int)+1) * 134570680670019965201858306380229160050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G003082P04LogArgument / pow2z q11EdgeS005G003082P04LogK)) = N3.frac (924296696827) 1099511627776 := root129_rdn_cert (924296696827 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P04LogDown = N3.frac (924296696827) (1099511627776) := by simp only [q11EdgeS005G003082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (924296696827 : Int) * 1099511627776 = (924296696827 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G003082P04LogArgument / pow2z q11EdgeS005G003082P04LogK)) = q11EdgeS005G003082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P04LogUp_exact : rup (q11EdgeS005G003082P04LogArgument / pow2z q11EdgeS005G003082P04LogK) = q11EdgeS005G003082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G003082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P04LogArgument = N3.frac (113125893797697248354152586616307378673642201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67285340335009982600929153190114580025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (134570680670019965201858306380229160050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (113125893797697248354152586616307378673642201 : Int) * 1 * (134570680670019965201858306380229160050000000 : Int) = (113125893797697248354152586616307378673642201 : Int) * 67285340335009982600929153190114580025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P04LogArgument / pow2z q11EdgeS005G003082P04LogK) = N3.frac (113125893797697248354152586616307378673642201) (134570680670019965201858306380229160050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (134570680670019965201858306380229160050000000 : Nat) := by decide +kernel
  have hInt17 : ((924296696828 : Int)-1) * 134570680670019965201858306380229160050000000 < (113125893797697248354152586616307378673642201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (113125893797697248354152586616307378673642201 : Int) * 1099511627776 ≤ (924296696828 : Int) * 134570680670019965201858306380229160050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G003082P04LogArgument / pow2z q11EdgeS005G003082P04LogK)) = N3.frac (924296696828) 1099511627776 := root129_rup_cert (924296696828 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P04LogUp = N3.frac (231074174207) (274877906944) := by simp only [q11EdgeS005G003082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (924296696828 : Int) * 274877906944 = (231074174207 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G003082P04LogArgument / pow2z q11EdgeS005G003082P04LogK)) = q11EdgeS005G003082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P04LogY_exact : logCoordinate q11EdgeS005G003082P04LogDown = q11EdgeS005G003082P04LogY := by
  have hBridge1 : q11EdgeS005G003082P04LogDown = N3.frac (924296696827) (1099511627776) := by simp only [q11EdgeS005G003082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((924296696827 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-175214930949 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082P04LogDown - (1 : Rat)) = N3.frac (-175214930949) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((924296696827 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2023808324603 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P04LogDown + (1 : Rat)) = N3.frac (2023808324603) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-175214930949 : Int) * 1099511627776 * (2023808324603 : Int) = (-175214930949 : Int) * 1099511627776 * (2023808324603 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G003082P04LogDown - (1 : Rat)) / (q11EdgeS005G003082P04LogDown + (1 : Rat))) = N3.frac (-175214930949) (2023808324603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G003082P04LogDown = ((q11EdgeS005G003082P04LogDown - (1 : Rat)) / (q11EdgeS005G003082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G003082P04LogDown = N3.frac (-175214930949) (2023808324603) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G003082P04LogY = N3.frac (-175214930949) (2023808324603) := by simp only [q11EdgeS005G003082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-175214930949 : Int) * 2023808324603 = (-175214930949 : Int) * 2023808324603 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G003082P04LogDown = q11EdgeS005G003082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G003082P04LogH0 : Rat := ((444880266169786233955489452981128709195135379427192256094463531016897411866284924141733823928209213394381286115246336387665068 : Rat) / 443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865)
def q11EdgeS005G003082P04LogH1 : Rat := ((108836611269405082794738449848396876666058430080527093434598510461003645249259432933005020677516718209 : Rat) / 325040148723912499244541299498122606124855270344659671355680109483271419310051943307002666420203025955)
def q11EdgeS005G003082P04LogH2 : Rat := ((5319117125549487243169397163857417005088034413256567579292662734679601440608 : Rat) / 26453125806243222574953075303668834379857682001447622015945645961708966998665)
def q11EdgeS005G003082P04LogH3 : Rat := ((185613757919508500247347562833456171234151162703175 : Rat) / 1291719563262894986332080333904934185470083226659837)
def q11EdgeS005G003082P04LogH4 : Rat := ((45330103930303585508549108 : Rat) / 405484213338507779695653291)
def q11EdgeS005G003082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P04LogP1 : Rat := ((30700272027462838040601 : Rat) / 4095800134732401815107609)
def q11EdgeS005G003082P04LogP2 : Rat := ((942506702560217196231002960188281372924441201 : Rat) / 16775578743673960861455588752012132278832249696881)
def q11EdgeS005G003082P04LogP3 : Rat := ((28935212156305673227961310446139032618659952348352598965693675201801 : Rat) / 68709417678553824870007987801737232155474498705058758482975703796646667529)
def q11EdgeS005G003082P04LogP4 : Rat := ((888318884370933728360582167271514828988213956308128451934454214944222420169807078106322401 : Rat) / 281420042185205627051550908656383208766108459172865516325264164054780449619092591607794516381128161)
def q11EdgeS005G003082P04LogP5 : Rat := ((27271631397319972004530306528631957052606163589347456648506355169067119128132498427431061388994688052628833803001 : Rat) / 1152640246698563409799400733302912882805801616904182597626168418811636238344883997822922397787953323529882230977269035277049)
def q11EdgeS005G003082P04LogP6 : Rat := ((837246502530419607739033174359916127049424304597129858365964072960015604854629983723603996459936293517000137099379582757523658073643601 : Rat) / 4720984077725964880311992500118424440934816612157412297674136213461530452353508697961048265073519560965212850233049287537516183498008659061062965841)
theorem q11EdgeS005G003082P04LogH6_exact : hsum (q11EdgeS005G003082P04LogY ^ 2) 6 0 = q11EdgeS005G003082P04LogH6 := by
  have hBridge1 : q11EdgeS005G003082P04LogY = N3.frac (-175214930949) (2023808324603) := by simp only [q11EdgeS005G003082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-175214930949 : Int) * (-175214930949 : Int) * (4095800134732401815107609 : Int) = (30700272027462838040601 : Int) * 2023808324603 * 2023808324603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) = N3.frac (30700272027462838040601) (4095800134732401815107609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P04LogY ^ 2) = (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) := pow_two q11EdgeS005G003082P04LogY
  have hBridge8 : (q11EdgeS005G003082P04LogY ^ 2) = N3.frac (30700272027462838040601) (4095800134732401815107609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G003082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G003082P04LogH5_exact : hsum (q11EdgeS005G003082P04LogY ^ 2) 5 1 = q11EdgeS005G003082P04LogH5 := by
  have hBridge1 : q11EdgeS005G003082P04LogY = N3.frac (-175214930949) (2023808324603) := by simp only [q11EdgeS005G003082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-175214930949 : Int) * (-175214930949 : Int) * (4095800134732401815107609 : Int) = (30700272027462838040601 : Int) * 2023808324603 * 2023808324603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) = N3.frac (30700272027462838040601) (4095800134732401815107609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P04LogY ^ 2) = (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) := pow_two q11EdgeS005G003082P04LogY
  have hBridge8 : (q11EdgeS005G003082P04LogY ^ 2) = N3.frac (30700272027462838040601) (4095800134732401815107609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30700272027462838040601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4095800134732401815107609 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH6)) = q11EdgeS005G003082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P04LogY ^ 2) 5 0 q11EdgeS005G003082P04LogH6 q11EdgeS005G003082P04LogH5 q11EdgeS005G003082P04LogH6_exact hBridge32
theorem q11EdgeS005G003082P04LogH4_exact : hsum (q11EdgeS005G003082P04LogY ^ 2) 4 2 = q11EdgeS005G003082P04LogH4 := by
  have hBridge1 : q11EdgeS005G003082P04LogY = N3.frac (-175214930949) (2023808324603) := by simp only [q11EdgeS005G003082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-175214930949 : Int) * (-175214930949 : Int) * (4095800134732401815107609 : Int) = (30700272027462838040601 : Int) * 2023808324603 * 2023808324603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) = N3.frac (30700272027462838040601) (4095800134732401815107609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P04LogY ^ 2) = (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) := pow_two q11EdgeS005G003082P04LogY
  have hBridge8 : (q11EdgeS005G003082P04LogY ^ 2) = N3.frac (30700272027462838040601) (4095800134732401815107609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P04LogH4 = N3.frac (45330103930303585508549108) (405484213338507779695653291) := by simp only [q11EdgeS005G003082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45053801482056419966183699 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30700272027462838040601 : Int) * (1 : Int) * (45053801482056419966183699 : Int) = (30700272027462838040601 : Int) * 4095800134732401815107609 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH5) = N3.frac (30700272027462838040601) (45053801482056419966183699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45053801482056419966183699 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (405484213338507779695653291 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45053801482056419966183699 + (30700272027462838040601 : Int) * 9) * (405484213338507779695653291 : Int) = (45330103930303585508549108 : Int) * 9 * 45053801482056419966183699 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH5)) = N3.frac (45330103930303585508549108) (405484213338507779695653291) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (405484213338507779695653291 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (405484213338507779695653291 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45330103930303585508549108 : Int) * 405484213338507779695653291 = (45330103930303585508549108 : Int) * 405484213338507779695653291 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH5)) = q11EdgeS005G003082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P04LogY ^ 2) 4 1 q11EdgeS005G003082P04LogH5 q11EdgeS005G003082P04LogH4 q11EdgeS005G003082P04LogH5_exact hBridge32
theorem q11EdgeS005G003082P04LogH3_exact : hsum (q11EdgeS005G003082P04LogY ^ 2) 3 3 = q11EdgeS005G003082P04LogH3 := by
  have hBridge1 : q11EdgeS005G003082P04LogY = N3.frac (-175214930949) (2023808324603) := by simp only [q11EdgeS005G003082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-175214930949 : Int) * (-175214930949 : Int) * (4095800134732401815107609 : Int) = (30700272027462838040601 : Int) * 2023808324603 * 2023808324603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) = N3.frac (30700272027462838040601) (4095800134732401815107609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P04LogY ^ 2) = (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) := pow_two q11EdgeS005G003082P04LogY
  have hBridge8 : (q11EdgeS005G003082P04LogY ^ 2) = N3.frac (30700272027462838040601) (4095800134732401815107609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P04LogH3 = N3.frac (185613757919508500247347562833456171234151162703175) (1291719563262894986332080333904934185470083226659837) := by simp only [q11EdgeS005G003082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P04LogH4 = N3.frac (45330103930303585508549108) (405484213338507779695653291) := by simp only [q11EdgeS005G003082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (405484213338507779695653291 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (184531366180413569476011476272133455067154746665691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30700272027462838040601 : Int) * (45330103930303585508549108 : Int) * (184531366180413569476011476272133455067154746665691 : Int) = (154627391299275824476583794474673738142345148212 : Int) * 4095800134732401815107609 * 405484213338507779695653291 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH4) = N3.frac (154627391299275824476583794474673738142345148212) (184531366180413569476011476272133455067154746665691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (184531366180413569476011476272133455067154746665691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1291719563262894986332080333904934185470083226659837 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 184531366180413569476011476272133455067154746665691 + (154627391299275824476583794474673738142345148212 : Int) * 7) * (1291719563262894986332080333904934185470083226659837 : Int) = (185613757919508500247347562833456171234151162703175 : Int) * 7 * 184531366180413569476011476272133455067154746665691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH4)) = N3.frac (185613757919508500247347562833456171234151162703175) (1291719563262894986332080333904934185470083226659837) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1291719563262894986332080333904934185470083226659837 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1291719563262894986332080333904934185470083226659837 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (185613757919508500247347562833456171234151162703175 : Int) * 1291719563262894986332080333904934185470083226659837 = (185613757919508500247347562833456171234151162703175 : Int) * 1291719563262894986332080333904934185470083226659837 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH4)) = q11EdgeS005G003082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P04LogY ^ 2) 3 2 q11EdgeS005G003082P04LogH4 q11EdgeS005G003082P04LogH3 q11EdgeS005G003082P04LogH4_exact hBridge32
theorem q11EdgeS005G003082P04LogH2_exact : hsum (q11EdgeS005G003082P04LogY ^ 2) 2 4 = q11EdgeS005G003082P04LogH2 := by
  have hBridge1 : q11EdgeS005G003082P04LogY = N3.frac (-175214930949) (2023808324603) := by simp only [q11EdgeS005G003082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-175214930949 : Int) * (-175214930949 : Int) * (4095800134732401815107609 : Int) = (30700272027462838040601 : Int) * 2023808324603 * 2023808324603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) = N3.frac (30700272027462838040601) (4095800134732401815107609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P04LogY ^ 2) = (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) := pow_two q11EdgeS005G003082P04LogY
  have hBridge8 : (q11EdgeS005G003082P04LogY ^ 2) = N3.frac (30700272027462838040601) (4095800134732401815107609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P04LogH2 = N3.frac (5319117125549487243169397163857417005088034413256567579292662734679601440608) (26453125806243222574953075303668834379857682001447622015945645961708966998665) := by simp only [q11EdgeS005G003082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P04LogH3 = N3.frac (185613757919508500247347562833456171234151162703175) (1291719563262894986332080333904934185470083226659837) := by simp only [q11EdgeS005G003082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1291719563262894986332080333904934185470083226659837 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5290625161248644514990615060733766875971536400289524403189129192341793399733 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30700272027462838040601 : Int) * (185613757919508500247347562833456171234151162703175 : Int) * (5290625161248644514990615060733766875971536400289524403189129192341793399733 : Int) = (5698392860168545635756420624730025823299602593408635220706708467561608175 : Int) * 4095800134732401815107609 * 1291719563262894986332080333904934185470083226659837 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH3) = N3.frac (5698392860168545635756420624730025823299602593408635220706708467561608175) (5290625161248644514990615060733766875971536400289524403189129192341793399733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5290625161248644514990615060733766875971536400289524403189129192341793399733 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (26453125806243222574953075303668834379857682001447622015945645961708966998665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5290625161248644514990615060733766875971536400289524403189129192341793399733 + (5698392860168545635756420624730025823299602593408635220706708467561608175 : Int) * 5) * (26453125806243222574953075303668834379857682001447622015945645961708966998665 : Int) = (5319117125549487243169397163857417005088034413256567579292662734679601440608 : Int) * 5 * 5290625161248644514990615060733766875971536400289524403189129192341793399733 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH3)) = N3.frac (5319117125549487243169397163857417005088034413256567579292662734679601440608) (26453125806243222574953075303668834379857682001447622015945645961708966998665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26453125806243222574953075303668834379857682001447622015945645961708966998665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26453125806243222574953075303668834379857682001447622015945645961708966998665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5319117125549487243169397163857417005088034413256567579292662734679601440608 : Int) * 26453125806243222574953075303668834379857682001447622015945645961708966998665 = (5319117125549487243169397163857417005088034413256567579292662734679601440608 : Int) * 26453125806243222574953075303668834379857682001447622015945645961708966998665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH3)) = q11EdgeS005G003082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P04LogY ^ 2) 2 3 q11EdgeS005G003082P04LogH3 q11EdgeS005G003082P04LogH2 q11EdgeS005G003082P04LogH3_exact hBridge32
theorem q11EdgeS005G003082P04LogH1_exact : hsum (q11EdgeS005G003082P04LogY ^ 2) 1 5 = q11EdgeS005G003082P04LogH1 := by
  have hBridge1 : q11EdgeS005G003082P04LogY = N3.frac (-175214930949) (2023808324603) := by simp only [q11EdgeS005G003082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-175214930949 : Int) * (-175214930949 : Int) * (4095800134732401815107609 : Int) = (30700272027462838040601 : Int) * 2023808324603 * 2023808324603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) = N3.frac (30700272027462838040601) (4095800134732401815107609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P04LogY ^ 2) = (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) := pow_two q11EdgeS005G003082P04LogY
  have hBridge8 : (q11EdgeS005G003082P04LogY ^ 2) = N3.frac (30700272027462838040601) (4095800134732401815107609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P04LogH1 = N3.frac (108836611269405082794738449848396876666058430080527093434598510461003645249259432933005020677516718209) (325040148723912499244541299498122606124855270344659671355680109483271419310051943307002666420203025955) := by simp only [q11EdgeS005G003082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P04LogH2 = N3.frac (5319117125549487243169397163857417005088034413256567579292662734679601440608) (26453125806243222574953075303668834379857682001447622015945645961708966998665) := by simp only [q11EdgeS005G003082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26453125806243222574953075303668834379857682001447622015945645961708966998665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (108346716241304166414847099832707535374951756781553223785226703161090473103350647769000888806734341985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30700272027462838040601 : Int) * (5319117125549487243169397163857417005088034413256567579292662734679601440608 : Int) * (108346716241304166414847099832707535374951756781553223785226703161090473103350647769000888806734341985 : Int) = (163298342700305459963783338563113763702224432991289883123935766637724048636261721334710623594125408 : Int) * 4095800134732401815107609 * 26453125806243222574953075303668834379857682001447622015945645961708966998665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH2) = N3.frac (163298342700305459963783338563113763702224432991289883123935766637724048636261721334710623594125408) (108346716241304166414847099832707535374951756781553223785226703161090473103350647769000888806734341985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (108346716241304166414847099832707535374951756781553223785226703161090473103350647769000888806734341985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (325040148723912499244541299498122606124855270344659671355680109483271419310051943307002666420203025955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 108346716241304166414847099832707535374951756781553223785226703161090473103350647769000888806734341985 + (163298342700305459963783338563113763702224432991289883123935766637724048636261721334710623594125408 : Int) * 3) * (325040148723912499244541299498122606124855270344659671355680109483271419310051943307002666420203025955 : Int) = (108836611269405082794738449848396876666058430080527093434598510461003645249259432933005020677516718209 : Int) * 3 * 108346716241304166414847099832707535374951756781553223785226703161090473103350647769000888806734341985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH2)) = N3.frac (108836611269405082794738449848396876666058430080527093434598510461003645249259432933005020677516718209) (325040148723912499244541299498122606124855270344659671355680109483271419310051943307002666420203025955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (325040148723912499244541299498122606124855270344659671355680109483271419310051943307002666420203025955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (325040148723912499244541299498122606124855270344659671355680109483271419310051943307002666420203025955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (108836611269405082794738449848396876666058430080527093434598510461003645249259432933005020677516718209 : Int) * 325040148723912499244541299498122606124855270344659671355680109483271419310051943307002666420203025955 = (108836611269405082794738449848396876666058430080527093434598510461003645249259432933005020677516718209 : Int) * 325040148723912499244541299498122606124855270344659671355680109483271419310051943307002666420203025955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH2)) = q11EdgeS005G003082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P04LogY ^ 2) 1 4 q11EdgeS005G003082P04LogH2 q11EdgeS005G003082P04LogH1 q11EdgeS005G003082P04LogH2_exact hBridge32
theorem q11EdgeS005G003082P04LogH0_exact : hsum (q11EdgeS005G003082P04LogY ^ 2) 0 6 = q11EdgeS005G003082P04LogH0 := by
  have hBridge1 : q11EdgeS005G003082P04LogY = N3.frac (-175214930949) (2023808324603) := by simp only [q11EdgeS005G003082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-175214930949 : Int) * (-175214930949 : Int) * (4095800134732401815107609 : Int) = (30700272027462838040601 : Int) * 2023808324603 * 2023808324603 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) = N3.frac (30700272027462838040601) (4095800134732401815107609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P04LogY ^ 2) = (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) := pow_two q11EdgeS005G003082P04LogY
  have hBridge8 : (q11EdgeS005G003082P04LogY ^ 2) = N3.frac (30700272027462838040601) (4095800134732401815107609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P04LogH0 = N3.frac (444880266169786233955489452981128709195135379427192256094463531016897411866284924141733823928209213394381286115246336387665068) (443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865) := by simp only [q11EdgeS005G003082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P04LogH1 = N3.frac (108836611269405082794738449848396876666058430080527093434598510461003645249259432933005020677516718209) (325040148723912499244541299498122606124855270344659671355680109483271419310051943307002666420203025955) := by simp only [q11EdgeS005G003082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (325040148723912499244541299498122606124855270344659671355680109483271419310051943307002666420203025955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30700272027462838040601 : Int) * (108836611269405082794738449848396876666058430080527093434598510461003645249259432933005020677516718209 : Int) * (443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865 : Int) = (1113771190839321182720170659507249314901756919081956008388689774417460103504584979908700779847183835376627188997757806001203 : Int) * 4095800134732401815107609 * 325040148723912499244541299498122606124855270344659671355680109483271419310051943307002666420203025955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH1) = N3.frac (1113771190839321182720170659507249314901756919081956008388689774417460103504584979908700779847183835376627188997757806001203) (443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865 + (1113771190839321182720170659507249314901756919081956008388689774417460103504584979908700779847183835376627188997757806001203 : Int) * 1) * (443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865 : Int) = (444880266169786233955489452981128709195135379427192256094463531016897411866284924141733823928209213394381286115246336387665068 : Int) * 1 * 443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH1)) = N3.frac (444880266169786233955489452981128709195135379427192256094463531016897411866284924141733823928209213394381286115246336387665068) (443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (444880266169786233955489452981128709195135379427192256094463531016897411866284924141733823928209213394381286115246336387665068 : Int) * 443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865 = (444880266169786233955489452981128709195135379427192256094463531016897411866284924141733823928209213394381286115246336387665068 : Int) * 443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P04LogY ^ 2) * q11EdgeS005G003082P04LogH1)) = q11EdgeS005G003082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P04LogY ^ 2) 0 5 q11EdgeS005G003082P04LogH1 q11EdgeS005G003082P04LogH0 q11EdgeS005G003082P04LogH1_exact hBridge32
theorem q11EdgeS005G003082P04LogP0_exact : (q11EdgeS005G003082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P04LogP0 := by
  have hBridge1 : q11EdgeS005G003082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G003082P04LogP1_exact : (q11EdgeS005G003082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P04LogP1 := by
  have hBridge1 : q11EdgeS005G003082P04LogP1 = N3.frac (30700272027462838040601) (4095800134732401815107609) := by simp only [q11EdgeS005G003082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P04LogY = N3.frac (-175214930949) (2023808324603) := by simp only [q11EdgeS005G003082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-175214930949 : Int) * (-175214930949 : Int) * (4095800134732401815107609 : Int) = (30700272027462838040601 : Int) * 2023808324603 * 2023808324603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) = N3.frac (30700272027462838040601) (4095800134732401815107609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P04LogY ^ 2) = (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) := pow_two q11EdgeS005G003082P04LogY
  have hBridge10 : (q11EdgeS005G003082P04LogY ^ 2) = N3.frac (30700272027462838040601) (4095800134732401815107609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (30700272027462838040601 : Int) * (4095800134732401815107609 : Int) = (30700272027462838040601 : Int) * 1 * 4095800134732401815107609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P04LogP0 * (q11EdgeS005G003082P04LogY ^ 2)) = N3.frac (30700272027462838040601) (4095800134732401815107609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30700272027462838040601 : Int) * 4095800134732401815107609 = (30700272027462838040601 : Int) * 4095800134732401815107609 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P04LogP0 * (q11EdgeS005G003082P04LogY ^ 2)) = q11EdgeS005G003082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P04LogY ^ 2) 0 q11EdgeS005G003082P04LogP0 q11EdgeS005G003082P04LogP1 q11EdgeS005G003082P04LogP0_exact hBridge19
theorem q11EdgeS005G003082P04LogP2_exact : (q11EdgeS005G003082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P04LogP2 := by
  have hBridge1 : q11EdgeS005G003082P04LogP2 = N3.frac (942506702560217196231002960188281372924441201) (16775578743673960861455588752012132278832249696881) := by simp only [q11EdgeS005G003082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P04LogP1 = N3.frac (30700272027462838040601) (4095800134732401815107609) := by simp only [q11EdgeS005G003082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P04LogY = N3.frac (-175214930949) (2023808324603) := by simp only [q11EdgeS005G003082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-175214930949 : Int) * (-175214930949 : Int) * (4095800134732401815107609 : Int) = (30700272027462838040601 : Int) * 2023808324603 * 2023808324603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) = N3.frac (30700272027462838040601) (4095800134732401815107609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P04LogY ^ 2) = (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) := pow_two q11EdgeS005G003082P04LogY
  have hBridge10 : (q11EdgeS005G003082P04LogY ^ 2) = N3.frac (30700272027462838040601) (4095800134732401815107609) := hBridge9.trans hBridge8
  have hInt11 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16775578743673960861455588752012132278832249696881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30700272027462838040601 : Int) * (30700272027462838040601 : Int) * (16775578743673960861455588752012132278832249696881 : Int) = (942506702560217196231002960188281372924441201 : Int) * 4095800134732401815107609 * 4095800134732401815107609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P04LogP1 * (q11EdgeS005G003082P04LogY ^ 2)) = N3.frac (942506702560217196231002960188281372924441201) (16775578743673960861455588752012132278832249696881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16775578743673960861455588752012132278832249696881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16775578743673960861455588752012132278832249696881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (942506702560217196231002960188281372924441201 : Int) * 16775578743673960861455588752012132278832249696881 = (942506702560217196231002960188281372924441201 : Int) * 16775578743673960861455588752012132278832249696881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P04LogP1 * (q11EdgeS005G003082P04LogY ^ 2)) = q11EdgeS005G003082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P04LogY ^ 2) 1 q11EdgeS005G003082P04LogP1 q11EdgeS005G003082P04LogP2 q11EdgeS005G003082P04LogP1_exact hBridge19
theorem q11EdgeS005G003082P04LogP3_exact : (q11EdgeS005G003082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P04LogP3 := by
  have hBridge1 : q11EdgeS005G003082P04LogP3 = N3.frac (28935212156305673227961310446139032618659952348352598965693675201801) (68709417678553824870007987801737232155474498705058758482975703796646667529) := by simp only [q11EdgeS005G003082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P04LogP2 = N3.frac (942506702560217196231002960188281372924441201) (16775578743673960861455588752012132278832249696881) := by simp only [q11EdgeS005G003082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P04LogY = N3.frac (-175214930949) (2023808324603) := by simp only [q11EdgeS005G003082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-175214930949 : Int) * (-175214930949 : Int) * (4095800134732401815107609 : Int) = (30700272027462838040601 : Int) * 2023808324603 * 2023808324603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) = N3.frac (30700272027462838040601) (4095800134732401815107609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P04LogY ^ 2) = (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) := pow_two q11EdgeS005G003082P04LogY
  have hBridge10 : (q11EdgeS005G003082P04LogY ^ 2) = N3.frac (30700272027462838040601) (4095800134732401815107609) := hBridge9.trans hBridge8
  have hInt11 : (16775578743673960861455588752012132278832249696881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (68709417678553824870007987801737232155474498705058758482975703796646667529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (942506702560217196231002960188281372924441201 : Int) * (30700272027462838040601 : Int) * (68709417678553824870007987801737232155474498705058758482975703796646667529 : Int) = (28935212156305673227961310446139032618659952348352598965693675201801 : Int) * 16775578743673960861455588752012132278832249696881 * 4095800134732401815107609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P04LogP2 * (q11EdgeS005G003082P04LogY ^ 2)) = N3.frac (28935212156305673227961310446139032618659952348352598965693675201801) (68709417678553824870007987801737232155474498705058758482975703796646667529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68709417678553824870007987801737232155474498705058758482975703796646667529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (68709417678553824870007987801737232155474498705058758482975703796646667529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28935212156305673227961310446139032618659952348352598965693675201801 : Int) * 68709417678553824870007987801737232155474498705058758482975703796646667529 = (28935212156305673227961310446139032618659952348352598965693675201801 : Int) * 68709417678553824870007987801737232155474498705058758482975703796646667529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P04LogP2 * (q11EdgeS005G003082P04LogY ^ 2)) = q11EdgeS005G003082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P04LogY ^ 2) 2 q11EdgeS005G003082P04LogP2 q11EdgeS005G003082P04LogP3 q11EdgeS005G003082P04LogP2_exact hBridge19
theorem q11EdgeS005G003082P04LogP4_exact : (q11EdgeS005G003082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P04LogP4 := by
  have hBridge1 : q11EdgeS005G003082P04LogP4 = N3.frac (888318884370933728360582167271514828988213956308128451934454214944222420169807078106322401) (281420042185205627051550908656383208766108459172865516325264164054780449619092591607794516381128161) := by simp only [q11EdgeS005G003082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P04LogP3 = N3.frac (28935212156305673227961310446139032618659952348352598965693675201801) (68709417678553824870007987801737232155474498705058758482975703796646667529) := by simp only [q11EdgeS005G003082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P04LogY = N3.frac (-175214930949) (2023808324603) := by simp only [q11EdgeS005G003082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-175214930949 : Int) * (-175214930949 : Int) * (4095800134732401815107609 : Int) = (30700272027462838040601 : Int) * 2023808324603 * 2023808324603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) = N3.frac (30700272027462838040601) (4095800134732401815107609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P04LogY ^ 2) = (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) := pow_two q11EdgeS005G003082P04LogY
  have hBridge10 : (q11EdgeS005G003082P04LogY ^ 2) = N3.frac (30700272027462838040601) (4095800134732401815107609) := hBridge9.trans hBridge8
  have hInt11 : (68709417678553824870007987801737232155474498705058758482975703796646667529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (281420042185205627051550908656383208766108459172865516325264164054780449619092591607794516381128161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28935212156305673227961310446139032618659952348352598965693675201801 : Int) * (30700272027462838040601 : Int) * (281420042185205627051550908656383208766108459172865516325264164054780449619092591607794516381128161 : Int) = (888318884370933728360582167271514828988213956308128451934454214944222420169807078106322401 : Int) * 68709417678553824870007987801737232155474498705058758482975703796646667529 * 4095800134732401815107609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P04LogP3 * (q11EdgeS005G003082P04LogY ^ 2)) = N3.frac (888318884370933728360582167271514828988213956308128451934454214944222420169807078106322401) (281420042185205627051550908656383208766108459172865516325264164054780449619092591607794516381128161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (281420042185205627051550908656383208766108459172865516325264164054780449619092591607794516381128161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (281420042185205627051550908656383208766108459172865516325264164054780449619092591607794516381128161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (888318884370933728360582167271514828988213956308128451934454214944222420169807078106322401 : Int) * 281420042185205627051550908656383208766108459172865516325264164054780449619092591607794516381128161 = (888318884370933728360582167271514828988213956308128451934454214944222420169807078106322401 : Int) * 281420042185205627051550908656383208766108459172865516325264164054780449619092591607794516381128161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P04LogP3 * (q11EdgeS005G003082P04LogY ^ 2)) = q11EdgeS005G003082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P04LogY ^ 2) 3 q11EdgeS005G003082P04LogP3 q11EdgeS005G003082P04LogP4 q11EdgeS005G003082P04LogP3_exact hBridge19
theorem q11EdgeS005G003082P04LogP5_exact : (q11EdgeS005G003082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P04LogP5 := by
  have hBridge1 : q11EdgeS005G003082P04LogP5 = N3.frac (27271631397319972004530306528631957052606163589347456648506355169067119128132498427431061388994688052628833803001) (1152640246698563409799400733302912882805801616904182597626168418811636238344883997822922397787953323529882230977269035277049) := by simp only [q11EdgeS005G003082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P04LogP4 = N3.frac (888318884370933728360582167271514828988213956308128451934454214944222420169807078106322401) (281420042185205627051550908656383208766108459172865516325264164054780449619092591607794516381128161) := by simp only [q11EdgeS005G003082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P04LogY = N3.frac (-175214930949) (2023808324603) := by simp only [q11EdgeS005G003082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-175214930949 : Int) * (-175214930949 : Int) * (4095800134732401815107609 : Int) = (30700272027462838040601 : Int) * 2023808324603 * 2023808324603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) = N3.frac (30700272027462838040601) (4095800134732401815107609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P04LogY ^ 2) = (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) := pow_two q11EdgeS005G003082P04LogY
  have hBridge10 : (q11EdgeS005G003082P04LogY ^ 2) = N3.frac (30700272027462838040601) (4095800134732401815107609) := hBridge9.trans hBridge8
  have hInt11 : (281420042185205627051550908656383208766108459172865516325264164054780449619092591607794516381128161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1152640246698563409799400733302912882805801616904182597626168418811636238344883997822922397787953323529882230977269035277049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (888318884370933728360582167271514828988213956308128451934454214944222420169807078106322401 : Int) * (30700272027462838040601 : Int) * (1152640246698563409799400733302912882805801616904182597626168418811636238344883997822922397787953323529882230977269035277049 : Int) = (27271631397319972004530306528631957052606163589347456648506355169067119128132498427431061388994688052628833803001 : Int) * 281420042185205627051550908656383208766108459172865516325264164054780449619092591607794516381128161 * 4095800134732401815107609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P04LogP4 * (q11EdgeS005G003082P04LogY ^ 2)) = N3.frac (27271631397319972004530306528631957052606163589347456648506355169067119128132498427431061388994688052628833803001) (1152640246698563409799400733302912882805801616904182597626168418811636238344883997822922397787953323529882230977269035277049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1152640246698563409799400733302912882805801616904182597626168418811636238344883997822922397787953323529882230977269035277049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1152640246698563409799400733302912882805801616904182597626168418811636238344883997822922397787953323529882230977269035277049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27271631397319972004530306528631957052606163589347456648506355169067119128132498427431061388994688052628833803001 : Int) * 1152640246698563409799400733302912882805801616904182597626168418811636238344883997822922397787953323529882230977269035277049 = (27271631397319972004530306528631957052606163589347456648506355169067119128132498427431061388994688052628833803001 : Int) * 1152640246698563409799400733302912882805801616904182597626168418811636238344883997822922397787953323529882230977269035277049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P04LogP4 * (q11EdgeS005G003082P04LogY ^ 2)) = q11EdgeS005G003082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P04LogY ^ 2) 4 q11EdgeS005G003082P04LogP4 q11EdgeS005G003082P04LogP5 q11EdgeS005G003082P04LogP4_exact hBridge19
theorem q11EdgeS005G003082P04LogP6_exact : (q11EdgeS005G003082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P04LogP6 := by
  have hBridge1 : q11EdgeS005G003082P04LogP6 = N3.frac (837246502530419607739033174359916127049424304597129858365964072960015604854629983723603996459936293517000137099379582757523658073643601) (4720984077725964880311992500118424440934816612157412297674136213461530452353508697961048265073519560965212850233049287537516183498008659061062965841) := by simp only [q11EdgeS005G003082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P04LogP5 = N3.frac (27271631397319972004530306528631957052606163589347456648506355169067119128132498427431061388994688052628833803001) (1152640246698563409799400733302912882805801616904182597626168418811636238344883997822922397787953323529882230977269035277049) := by simp only [q11EdgeS005G003082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P04LogY = N3.frac (-175214930949) (2023808324603) := by simp only [q11EdgeS005G003082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-175214930949 : Int) * (-175214930949 : Int) * (4095800134732401815107609 : Int) = (30700272027462838040601 : Int) * 2023808324603 * 2023808324603 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) = N3.frac (30700272027462838040601) (4095800134732401815107609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P04LogY ^ 2) = (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) := pow_two q11EdgeS005G003082P04LogY
  have hBridge10 : (q11EdgeS005G003082P04LogY ^ 2) = N3.frac (30700272027462838040601) (4095800134732401815107609) := hBridge9.trans hBridge8
  have hInt11 : (1152640246698563409799400733302912882805801616904182597626168418811636238344883997822922397787953323529882230977269035277049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4720984077725964880311992500118424440934816612157412297674136213461530452353508697961048265073519560965212850233049287537516183498008659061062965841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27271631397319972004530306528631957052606163589347456648506355169067119128132498427431061388994688052628833803001 : Int) * (30700272027462838040601 : Int) * (4720984077725964880311992500118424440934816612157412297674136213461530452353508697961048265073519560965212850233049287537516183498008659061062965841 : Int) = (837246502530419607739033174359916127049424304597129858365964072960015604854629983723603996459936293517000137099379582757523658073643601 : Int) * 1152640246698563409799400733302912882805801616904182597626168418811636238344883997822922397787953323529882230977269035277049 * 4095800134732401815107609 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P04LogP5 * (q11EdgeS005G003082P04LogY ^ 2)) = N3.frac (837246502530419607739033174359916127049424304597129858365964072960015604854629983723603996459936293517000137099379582757523658073643601) (4720984077725964880311992500118424440934816612157412297674136213461530452353508697961048265073519560965212850233049287537516183498008659061062965841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4720984077725964880311992500118424440934816612157412297674136213461530452353508697961048265073519560965212850233049287537516183498008659061062965841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4720984077725964880311992500118424440934816612157412297674136213461530452353508697961048265073519560965212850233049287537516183498008659061062965841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (837246502530419607739033174359916127049424304597129858365964072960015604854629983723603996459936293517000137099379582757523658073643601 : Int) * 4720984077725964880311992500118424440934816612157412297674136213461530452353508697961048265073519560965212850233049287537516183498008659061062965841 = (837246502530419607739033174359916127049424304597129858365964072960015604854629983723603996459936293517000137099379582757523658073643601 : Int) * 4720984077725964880311992500118424440934816612157412297674136213461530452353508697961048265073519560965212850233049287537516183498008659061062965841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P04LogP5 * (q11EdgeS005G003082P04LogY ^ 2)) = q11EdgeS005G003082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P04LogY ^ 2) 5 q11EdgeS005G003082P04LogP5 q11EdgeS005G003082P04LogP6 q11EdgeS005G003082P04LogP5_exact hBridge19
def q11EdgeS005G003082P04LogPositive : QI := ⟨((285630534547 : Rat) / 549755813888), ((71407633637 : Rat) / 137438953472)⟩
theorem q11EdgeS005G003082P04LogPositive_exact : logPos q11EdgeS005G003082P04LogArgument q11EdgeS005G003082P04LogK = q11EdgeS005G003082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G003082P04LogArgument q11EdgeS005G003082P04LogK q11EdgeS005G003082P04LogDown q11EdgeS005G003082P04LogUp q11EdgeS005G003082P04LogY q11EdgeS005G003082P04LogH0 q11EdgeS005G003082P04LogP6 q11EdgeS005G003082P04LogPositive
    q11EdgeS005G003082P04LogDown_exact q11EdgeS005G003082P04LogUp_exact q11EdgeS005G003082P04LogY_exact q11EdgeS005G003082P04LogH0_exact q11EdgeS005G003082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P04LogDown = N3.frac (924296696827) (1099511627776) := by simp only [q11EdgeS005G003082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P04LogUp = N3.frac (231074174207) (274877906944) := by simp only [q11EdgeS005G003082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P04LogY = N3.frac (-175214930949) (2023808324603) := by simp only [q11EdgeS005G003082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G003082P04LogH0 = N3.frac (444880266169786233955489452981128709195135379427192256094463531016897411866284924141733823928209213394381286115246336387665068) (443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865) := by simp only [q11EdgeS005G003082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P04LogP6 = N3.frac (837246502530419607739033174359916127049424304597129858365964072960015604854629983723603996459936293517000137099379582757523658073643601) (4720984077725964880311992500118424440934816612157412297674136213461530452353508697961048265073519560965212850233049287537516183498008659061062965841) := by simp only [q11EdgeS005G003082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (924296696827 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G003082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2023808324603 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-175214930949 : Int) * 1 < (0 : Int) * 2023808324603 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G003082P04LogY) = N3.frac (175214930949) (2023808324603) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-175214930949) (2023808324603))
  have hInt18 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (898098326718288163295937382495983432922586588604368257196726691145412558049848734692201411774560711645509981713802584759267336641755570595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-175214930949 : Int) * (444880266169786233955489452981128709195135379427192256094463531016897411866284924141733823928209213394381286115246336387665068 : Int) * (898098326718288163295937382495983432922586588604368257196726691145412558049848734692201411774560711645509981713802584759267336641755570595 : Int) = (-77949665117511835692601843643586248981707146873042406324538952008324399772367926204653595048718901258122122951260699286289960984959389532 : Int) * 2023808324603 * 443766494978946912772769282321621459880233622508110300086074841242479951762780339161825123148362029559004658926248578581663865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogH0) = N3.frac (-77949665117511835692601843643586248981707146873042406324538952008324399772367926204653595048718901258122122951260699286289960984959389532) (898098326718288163295937382495983432922586588604368257196726691145412558049848734692201411774560711645509981713802584759267336641755570595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (898098326718288163295937382495983432922586588604368257196726691145412558049848734692201411774560711645509981713802584759267336641755570595 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (898098326718288163295937382495983432922586588604368257196726691145412558049848734692201411774560711645509981713802584759267336641755570595 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-77949665117511835692601843643586248981707146873042406324538952008324399772367926204653595048718901258122122951260699286289960984959389532 : Int) * (898098326718288163295937382495983432922586588604368257196726691145412558049848734692201411774560711645509981713802584759267336641755570595 : Int) = (-155899330235023671385203687287172497963414293746084812649077904016648799544735852409307190097437802516244245902521398572579921969918779064 : Int) * 1 * 898098326718288163295937382495983432922586588604368257196726691145412558049848734692201411774560711645509981713802584759267336641755570595 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogH0)) = N3.frac (-155899330235023671385203687287172497963414293746084812649077904016648799544735852409307190097437802516244245902521398572579921969918779064) (898098326718288163295937382495983432922586588604368257196726691145412558049848734692201411774560711645509981713802584759267336641755570595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4720984077725964880311992500118424440934816612157412297674136213461530452353508697961048265073519560965212850233049287537516183498008659061062965841 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9554366876820024114575830961593369846900338138981345023463802323810790319969819156309137051492059463297555535995433836711223434833103620281156475970964428886123 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (175214930949 : Int) * (837246502530419607739033174359916127049424304597129858365964072960015604854629983723603996459936293517000137099379582757523658073643601 : Int) * (9554366876820024114575830961593369846900338138981345023463802323810790319969819156309137051492059463297555535995433836711223434833103620281156475970964428886123 : Int) = (146698088128159225341990363657492981474396390640188451397178545015503932242566461781076268141148178113520175379491326743599938759607349906050707349 : Int) * 2023808324603 * 4720984077725964880311992500118424440934816612157412297674136213461530452353508697961048265073519560965212850233049287537516183498008659061062965841 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G003082P04LogY) * q11EdgeS005G003082P04LogP6) = N3.frac (146698088128159225341990363657492981474396390640188451397178545015503932242566461781076268141148178113520175379491326743599938759607349906050707349) (9554366876820024114575830961593369846900338138981345023463802323810790319969819156309137051492059463297555535995433836711223434833103620281156475970964428886123) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2023808324603 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-175214930949 : Int) * (-175214930949 : Int) * (4095800134732401815107609 : Int) = (30700272027462838040601 : Int) * 2023808324603 * 2023808324603 := by decide +kernel
  have hBridge37 : (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) = N3.frac (30700272027462838040601) (4095800134732401815107609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G003082P04LogY ^ 2) = (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogY) := pow_two q11EdgeS005G003082P04LogY
  have hBridge39 : (q11EdgeS005G003082P04LogY ^ 2) = N3.frac (30700272027462838040601) (4095800134732401815107609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4095800134732401815107609 - (30700272027462838040601 : Int) * 1) * (4095800134732401815107609 : Int) = (4065099862704938977067008 : Int) * 1 * 4095800134732401815107609 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G003082P04LogY ^ 2)) = N3.frac (4065099862704938977067008) (4095800134732401815107609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9554366876820024114575830961593369846900338138981345023463802323810790319969819156309137051492059463297555535995433836711223434833103620281156475970964428886123 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4095800134732401815107609 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (9482751648410515951254363938822985892589099838852871020170270332767969146089317998839033397946600158777542946691867449658961005554130661363035145462289191141376 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4065099862704938977067008 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (146698088128159225341990363657492981474396390640188451397178545015503932242566461781076268141148178113520175379491326743599938759607349906050707349 : Int) * 4095800134732401815107609 * (9482751648410515951254363938822985892589099838852871020170270332767969146089317998839033397946600158777542946691867449658961005554130661363035145462289191141376 : Int) = (146698088128159225341990363657492981474396390640188451397178545015503932242566461781076268141148178113520175379491326743599938759607349906050707349 : Int) * 9554366876820024114575830961593369846900338138981345023463802323810790319969819156309137051492059463297555535995433836711223434833103620281156475970964428886123 * (4065099862704938977067008 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G003082P04LogY) * q11EdgeS005G003082P04LogP6) / ((1 : Rat) - (q11EdgeS005G003082P04LogY ^ 2))) = N3.frac (146698088128159225341990363657492981474396390640188451397178545015503932242566461781076268141148178113520175379491326743599938759607349906050707349) (9482751648410515951254363938822985892589099838852871020170270332767969146089317998839033397946600158777542946691867449658961005554130661363035145462289191141376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (9482751648410515951254363938822985892589099838852871020170270332767969146089317998839033397946600158777542946691867449658961005554130661363035145462289191141376 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4741375824205257975627181969411492946294549919426435510085135166383984573044658999419516698973300079388771473345933724829480502777065330681517572731144595570688 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (146698088128159225341990363657492981474396390640188451397178545015503932242566461781076268141148178113520175379491326743599938759607349906050707349 : Int) * (4741375824205257975627181969411492946294549919426435510085135166383984573044658999419516698973300079388771473345933724829480502777065330681517572731144595570688 : Int) = (146698088128159225341990363657492981474396390640188451397178545015503932242566461781076268141148178113520175379491326743599938759607349906050707349 : Int) * 1 * 9482751648410515951254363938822985892589099838852871020170270332767969146089317998839033397946600158777542946691867449658961005554130661363035145462289191141376 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G003082P04LogY) * q11EdgeS005G003082P04LogP6) / ((1 : Rat) - (q11EdgeS005G003082P04LogY ^ 2)))) = N3.frac (146698088128159225341990363657492981474396390640188451397178545015503932242566461781076268141148178113520175379491326743599938759607349906050707349) (4741375824205257975627181969411492946294549919426435510085135166383984573044658999419516698973300079388771473345933724829480502777065330681517572731144595570688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G003082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G003082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G003082P04LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G003082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((231074174207 : Int) * 1099511627776 - (924296696827 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G003082P04LogUp - q11EdgeS005G003082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (924296696827 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (924296696827 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (924296696827 : Int) = (1 : Int) * 1099511627776 * (924296696827 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082P04LogUp - q11EdgeS005G003082P04LogDown) / q11EdgeS005G003082P04LogDown) = N3.frac (1) (924296696827) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (898098326718288163295937382495983432922586588604368257196726691145412558049848734692201411774560711645509981713802584759267336641755570595 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4741375824205257975627181969411492946294549919426435510085135166383984573044658999419516698973300079388771473345933724829480502777065330681517572731144595570688 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (37253667190184169808499286902518873149457177938350564722097490593017021645350892138296202634790214909483204433432336409374489664676941883926209500030421822341120 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-155899330235023671385203687287172497963414293746084812649077904016648799544735852409307190097437802516244245902521398572579921969918779064 : Int) * 4741375824205257975627181969411492946294549919426435510085135166383984573044658999419516698973300079388771473345933724829480502777065330681517572731144595570688 - (146698088128159225341990363657492981474396390640188451397178545015503932242566461781076268141148178113520175379491326743599938759607349906050707349 : Int) * 898098326718288163295937382495983432922586588604368257196726691145412558049848734692201411774560711645509981713802584759267336641755570595) * (37253667190184169808499286902518873149457177938350564722097490593017021645350892138296202634790214909483204433432336409374489664676941883926209500030421822341120 : Int) = (-6466799448309179857386661218713750355574632762922192148621738548288973438655340024439240433151094511766445019334281328409716499645715032621281542094419940001829 : Int) * 898098326718288163295937382495983432922586588604368257196726691145412558049848734692201411774560711645509981713802584759267336641755570595 * 4741375824205257975627181969411492946294549919426435510085135166383984573044658999419516698973300079388771473345933724829480502777065330681517572731144595570688 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082P04LogY) * q11EdgeS005G003082P04LogP6) / ((1 : Rat) - (q11EdgeS005G003082P04LogY ^ 2))))) = N3.frac (-6466799448309179857386661218713750355574632762922192148621738548288973438655340024439240433151094511766445019334281328409716499645715032621281542094419940001829) (37253667190184169808499286902518873149457177938350564722097490593017021645350892138296202634790214909483204433432336409374489664676941883926209500030421822341120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G003082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (37253667190184169808499286902518873149457177938350564722097490593017021645350892138296202634790214909483204433432336409374489664676941883926209500030421822341120 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (3552786559122483235216072740795028033204763215861374351701497134496404804740037168340320838431378832767792170851930275857399908511823833840008687975923712000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-6466799448309179857386661218713750355574632762922192148621738548288973438655340024439240433151094511766445019334281328409716499645715032621281542094419940001829 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 37253667190184169808499286902518873149457177938350564722097490593017021645350892138296202634790214909483204433432336409374489664676941883926209500030421822341120) * (3552786559122483235216072740795028033204763215861374351701497134496404804740037168340320838431378832767792170851930275857399908511823833840008687975923712000000000000000000000 : Int) = (1845881932266761524938714549867014341907893619361752359980483422781836203972316167493699471071011808764412968391164772854087101501911758419042272518278611913192629267256492779 : Int) * 37253667190184169808499286902518873149457177938350564722097490593017021645350892138296202634790214909483204433432336409374489664676941883926209500030421822341120 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082P04LogY) * q11EdgeS005G003082P04LogP6) / ((1 : Rat) - (q11EdgeS005G003082P04LogY ^ 2))))) + ((q11EdgeS005G003082P04LogK : Rat) * L2.lo)) = N3.frac (1845881932266761524938714549867014341907893619361752359980483422781836203972316167493699471071011808764412968391164772854087101501911758419042272518278611913192629267256492779) (3552786559122483235216072740795028033204763215861374351701497134496404804740037168340320838431378832767792170851930275857399908511823833840008687975923712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (898098326718288163295937382495983432922586588604368257196726691145412558049848734692201411774560711645509981713802584759267336641755570595 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4741375824205257975627181969411492946294549919426435510085135166383984573044658999419516698973300079388771473345933724829480502777065330681517572731144595570688 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (260775670331289188659495008317632112046200245568453953054682434151119151517456244968073418443531504366382431034026354865621427652738593187483466500212952756387840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-155899330235023671385203687287172497963414293746084812649077904016648799544735852409307190097437802516244245902521398572579921969918779064 : Int) * 4741375824205257975627181969411492946294549919426435510085135166383984573044658999419516698973300079388771473345933724829480502777065330681517572731144595570688 + (146698088128159225341990363657492981474396390640188451397178545015503932242566461781076268141148178113520175379491326743599938759607349906050707349 : Int) * 898098326718288163295937382495983432922586588604368257196726691145412558049848734692201411774560711645509981713802584759267336641755570595) * (260775670331289188659495008317632112046200245568453953054682434151119151517456244968073418443531504366382431034026354865621427652738593187483466500212952756387840 : Int) = (-45267596138148122212012531016208633549020105112493161437381749108369124430635674738528000721261743192869588835747482079576271451578209235085413986171274002204413 : Int) * 898098326718288163295937382495983432922586588604368257196726691145412558049848734692201411774560711645509981713802584759267336641755570595 * 4741375824205257975627181969411492946294549919426435510085135166383984573044658999419516698973300079388771473345933724829480502777065330681517572731144595570688 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P04LogY) * q11EdgeS005G003082P04LogP6) / ((1 : Rat) - (q11EdgeS005G003082P04LogY ^ 2))))) = N3.frac (-45267596138148122212012531016208633549020105112493161437381749108369124430635674738528000721261743192869588835747482079576271451578209235085413986171274002204413) (260775670331289188659495008317632112046200245568453953054682434151119151517456244968073418443531504366382431034026354865621427652738593187483466500212952756387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (260775670331289188659495008317632112046200245568453953054682434151119151517456244968073418443531504366382431034026354865621427652738593187483466500212952756387840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (924296696827 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (260775670331289188659495008317632112046200245568453953054682434151119151517456244968073418443531504366382431034026354865621427652738593187483466500212952756387840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-45267596138148122212012531016208633549020105112493161437381749108369124430635674738528000721261743192869588835747482079576271451578209235085413986171274002204413 : Int) * 924296696827 + (1 : Int) * 260775670331289188659495008317632112046200245568453953054682434151119151517456244968073418443531504366382431034026354865621427652738593187483466500212952756387840) * (260775670331289188659495008317632112046200245568453953054682434151119151517456244968073418443531504366382431034026354865621427652738593187483466500212952756387840 : Int) = (-45267596137865988053980266190318990860838411548460406669086693167073548090395595033494726071424029953842990978373570182583186001825244024110521175658352821962493 : Int) * 260775670331289188659495008317632112046200245568453953054682434151119151517456244968073418443531504366382431034026354865621427652738593187483466500212952756387840 * 924296696827 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P04LogY) * q11EdgeS005G003082P04LogP6) / ((1 : Rat) - (q11EdgeS005G003082P04LogY ^ 2))))) + ((q11EdgeS005G003082P04LogUp - q11EdgeS005G003082P04LogDown) / q11EdgeS005G003082P04LogDown)) = N3.frac (-45267596137865988053980266190318990860838411548460406669086693167073548090395595033494726071424029953842990978373570182583186001825244024110521175658352821962493) (260775670331289188659495008317632112046200245568453953054682434151119151517456244968073418443531504366382431034026354865621427652738593187483466500212952756387840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G003082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (260775670331289188659495008317632112046200245568453953054682434151119151517456244968073418443531504366382431034026354865621427652738593187483466500212952756387840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (24869505913857382646512509185565196232433342511029620461910479941474833633180260178382245869019651829374545195963511931001799359582766836880060815831465984000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-45267596137865988053980266190318990860838411548460406669086693167073548090395595033494726071424029953842990978373570182583186001825244024110521175658352821962493 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 260775670331289188659495008317632112046200245568453953054682434151119151517456244968073418443531504366382431034026354865621427652738593187483466500212952756387840) * (24869505913857382646512509185565196232433342511029620461910479941474833633180260178382245869019651829374545195963511931001799359582766836880060815831465984000000000000000000000 : Int) = (12921173525895776008813549648275695892092925547354067751563487425174692868461584606832715537318620430047694594142085086905338142856749652750441355039995318872637241016216759187 : Int) * 260775670331289188659495008317632112046200245568453953054682434151119151517456244968073418443531504366382431034026354865621427652738593187483466500212952756387840 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P04LogY) * q11EdgeS005G003082P04LogP6) / ((1 : Rat) - (q11EdgeS005G003082P04LogY ^ 2))))) + ((q11EdgeS005G003082P04LogUp - q11EdgeS005G003082P04LogDown) / q11EdgeS005G003082P04LogDown)) + ((q11EdgeS005G003082P04LogK : Rat) * L2.hi)) = N3.frac (12921173525895776008813549648275695892092925547354067751563487425174692868461584606832715537318620430047694594142085086905338142856749652750441355039995318872637241016216759187) (24869505913857382646512509185565196232433342511029620461910479941474833633180260178382245869019651829374545195963511931001799359582766836880060815831465984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3552786559122483235216072740795028033204763215861374351701497134496404804740037168340320838431378832767792170851930275857399908511823833840008687975923712000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (571261069094 : Int) * 3552786559122483235216072740795028033204763215861374351701497134496404804740037168340320838431378832767792170851930275857399908511823833840008687975923712000000000000000000000 ≤ (1845881932266761524938714549867014341907893619361752359980483422781836203972316167493699471071011808764412968391164772854087101501911758419042272518278611913192629267256492779 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1845881932266761524938714549867014341907893619361752359980483422781836203972316167493699471071011808764412968391164772854087101501911758419042272518278611913192629267256492779 : Int) * 1099511627776 < ((571261069094 : Int)+1) * 3552786559122483235216072740795028033204763215861374351701497134496404804740037168340320838431378832767792170851930275857399908511823833840008687975923712000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082P04LogY) * q11EdgeS005G003082P04LogP6) / ((1 : Rat) - (q11EdgeS005G003082P04LogY ^ 2))))) + ((q11EdgeS005G003082P04LogK : Rat) * L2.lo))) = N3.frac (571261069094) 1099511627776 := root129_rdn_cert (571261069094 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (24869505913857382646512509185565196232433342511029620461910479941474833633180260178382245869019651829374545195963511931001799359582766836880060815831465984000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((571261069096 : Int)-1) * 24869505913857382646512509185565196232433342511029620461910479941474833633180260178382245869019651829374545195963511931001799359582766836880060815831465984000000000000000000000 < (12921173525895776008813549648275695892092925547354067751563487425174692868461584606832715537318620430047694594142085086905338142856749652750441355039995318872637241016216759187 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (12921173525895776008813549648275695892092925547354067751563487425174692868461584606832715537318620430047694594142085086905338142856749652750441355039995318872637241016216759187 : Int) * 1099511627776 ≤ (571261069096 : Int) * 24869505913857382646512509185565196232433342511029620461910479941474833633180260178382245869019651829374545195963511931001799359582766836880060815831465984000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P04LogY) * q11EdgeS005G003082P04LogP6) / ((1 : Rat) - (q11EdgeS005G003082P04LogY ^ 2))))) + ((q11EdgeS005G003082P04LogUp - q11EdgeS005G003082P04LogDown) / q11EdgeS005G003082P04LogDown)) + ((q11EdgeS005G003082P04LogK : Rat) * L2.hi))) = N3.frac (571261069096) 1099511627776 := root129_rup_cert (571261069096 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G003082P04LogPositive.lo = N3.frac (285630534547) (549755813888) := by simp only [q11EdgeS005G003082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G003082P04LogPositive.hi = N3.frac (71407633637) (137438953472) := by simp only [q11EdgeS005G003082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (571261069094 : Int) * 549755813888 = (285630534547 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082P04LogY) * q11EdgeS005G003082P04LogP6) / ((1 : Rat) - (q11EdgeS005G003082P04LogY ^ 2))))) + ((q11EdgeS005G003082P04LogK : Rat) * L2.lo))) = q11EdgeS005G003082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (571261069096 : Int) * 137438953472 = (71407633637 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G003082P04LogY * q11EdgeS005G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P04LogY) * q11EdgeS005G003082P04LogP6) / ((1 : Rat) - (q11EdgeS005G003082P04LogY ^ 2))))) + ((q11EdgeS005G003082P04LogUp - q11EdgeS005G003082P04LogDown) / q11EdgeS005G003082P04LogDown)) + ((q11EdgeS005G003082P04LogK : Rat) * L2.hi))) = q11EdgeS005G003082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G003082P04LogValue : QI := ⟨((285630534547 : Rat) / 549755813888), ((71407633637 : Rat) / 137438953472)⟩
theorem q11EdgeS005G003082P04LogValue_exact : logI q11EdgeS005G003082P04LogArgument = q11EdgeS005G003082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G003082P04LogArgument q11EdgeS005G003082P04LogK q11EdgeS005G003082P04LogPositive q11EdgeS005G003082P04LogValue q11EdgeS005G003082P04LogK_exact q11EdgeS005G003082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P04LogArgument = N3.frac (113125893797697248354152586616307378673642201) (67285340335009982600929153190114580025000000) := by simp only [q11EdgeS005G003082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (67285340335009982600929153190114580025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 67285340335009982600929153190114580025000000 < (113125893797697248354152586616307378673642201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G003082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P04LogPositive.lo = N3.frac (285630534547) (549755813888) := by simp only [q11EdgeS005G003082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G003082P04LogPositive.hi = N3.frac (71407633637) (137438953472) := by simp only [q11EdgeS005G003082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G003082P04LogValue.lo = N3.frac (285630534547) (549755813888) := by simp only [q11EdgeS005G003082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G003082P04LogValue.hi = N3.frac (71407633637) (137438953472) := by simp only [q11EdgeS005G003082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (285630534547 : Int) * 549755813888 = (285630534547 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082P04LogPositive.lo = q11EdgeS005G003082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (71407633637 : Int) * 137438953472 = (71407633637 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G003082P04LogPositive.hi = q11EdgeS005G003082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G003082P04AtanMagnitude : Rat := ((5398871677354712783899 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082P04AtanReduced : Rat := ((5398871677354712783899 : Rat) / 9163955391050000000000)
def q11EdgeS005G003082P04AtanRatio : Rat := ((1633787963659425567798 : Rat) / 23726782459454712783899)
def q11EdgeS005G003082P04AtanDown : Rat := ((75710596935 : Rat) / 1099511627776)
def q11EdgeS005G003082P04AtanUp : Rat := ((9463824617 : Rat) / 137438953472)
def q11EdgeS005G003082P04AtanIndex : Nat := 2
theorem q11EdgeS005G003082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G003082P04AtanArgument = q11EdgeS005G003082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G003082P04AtanArgument = N3.frac (5398871677354712783899) (9163955391050000000000) := by simp only [q11EdgeS005G003082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9163955391050000000000 ≤ (5398871677354712783899 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G003082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P04AtanMagnitude = N3.frac (5398871677354712783899) (9163955391050000000000) := by simp only [q11EdgeS005G003082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5398871677354712783899 : Int) * 9163955391050000000000 = (5398871677354712783899 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P04AtanArgument = q11EdgeS005G003082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082P04AtanMagnitude = q11EdgeS005G003082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G003082P04AtanMagnitude = N3.frac (5398871677354712783899) (9163955391050000000000) := by simp only [q11EdgeS005G003082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (5398871677354712783899 : Int) * 1 ≤ (1 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G003082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P04AtanReduced = N3.frac (5398871677354712783899) (9163955391050000000000) := by simp only [q11EdgeS005G003082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5398871677354712783899 : Int) * 9163955391050000000000 = (5398871677354712783899 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P04AtanMagnitude = q11EdgeS005G003082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P04AtanIndex_exact : atIdx q11EdgeS005G003082P04AtanReduced = q11EdgeS005G003082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G003082P04AtanReduced = N3.frac (5398871677354712783899) (9163955391050000000000) := by simp only [q11EdgeS005G003082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 9163955391050000000000 ≤ (5398871677354712783899 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 9163955391050000000000 ≤ (5398871677354712783899 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (5398871677354712783899 : Int) * 8 < (5 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G003082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G003082P04AtanIndex]
theorem q11EdgeS005G003082P04AtanRatio_exact : (q11EdgeS005G003082P04AtanReduced - (q11EdgeS005G003082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082P04AtanReduced * ((q11EdgeS005G003082P04AtanIndex : Rat) / 4)) = q11EdgeS005G003082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G003082P04AtanReduced = N3.frac (5398871677354712783899) (9163955391050000000000) := by simp only [q11EdgeS005G003082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G003082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G003082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G003082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G003082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((5398871677354712783899 : Int) * 2 - (1 : Int) * 9163955391050000000000) * (9163955391050000000000 : Int) = (816893981829712783899 : Int) * 9163955391050000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G003082P04AtanReduced - ((q11EdgeS005G003082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (816893981829712783899) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18327910782100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5398871677354712783899 : Int) * (1 : Int) * (18327910782100000000000 : Int) = (5398871677354712783899 : Int) * 9163955391050000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P04AtanReduced * ((q11EdgeS005G003082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (5398871677354712783899) (18327910782100000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (18327910782100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18327910782100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 18327910782100000000000 + (5398871677354712783899 : Int) * 1) * (18327910782100000000000 : Int) = (23726782459454712783899 : Int) * 1 * 18327910782100000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G003082P04AtanReduced * ((q11EdgeS005G003082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (23726782459454712783899) (18327910782100000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (18327910782100000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23726782459454712783899 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23726782459454712783899 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (816893981829712783899 : Int) * 18327910782100000000000 * (23726782459454712783899 : Int) = (1633787963659425567798 : Int) * 9163955391050000000000 * (23726782459454712783899 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G003082P04AtanReduced - ((q11EdgeS005G003082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P04AtanReduced * ((q11EdgeS005G003082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1633787963659425567798) (23726782459454712783899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G003082P04AtanRatio = N3.frac (1633787963659425567798) (23726782459454712783899) := by simp only [q11EdgeS005G003082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (23726782459454712783899 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (23726782459454712783899 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1633787963659425567798 : Int) * 23726782459454712783899 = (1633787963659425567798 : Int) * 23726782459454712783899 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082P04AtanReduced - ((q11EdgeS005G003082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P04AtanReduced * ((q11EdgeS005G003082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082P04AtanDown_exact : rdn q11EdgeS005G003082P04AtanRatio = q11EdgeS005G003082P04AtanDown := by
  have hBridge1 : q11EdgeS005G003082P04AtanRatio = N3.frac (1633787963659425567798) (23726782459454712783899) := by simp only [q11EdgeS005G003082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (23726782459454712783899 : Nat) := by decide +kernel
  have hInt3 : (75710596935 : Int) * 23726782459454712783899 ≤ (1633787963659425567798 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1633787963659425567798 : Int) * 1099511627776 < ((75710596935 : Int)+1) * 23726782459454712783899 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G003082P04AtanRatio) = N3.frac (75710596935) 1099511627776 := root129_rdn_cert (75710596935 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P04AtanDown = N3.frac (75710596935) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (75710596935 : Int) * 1099511627776 = (75710596935 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G003082P04AtanRatio) = q11EdgeS005G003082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G003082P04AtanUp_exact : rup q11EdgeS005G003082P04AtanRatio = q11EdgeS005G003082P04AtanUp := by
  have hBridge1 : q11EdgeS005G003082P04AtanRatio = N3.frac (1633787963659425567798) (23726782459454712783899) := by simp only [q11EdgeS005G003082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (23726782459454712783899 : Nat) := by decide +kernel
  have hInt3 : ((75710596936 : Int)-1) * 23726782459454712783899 < (1633787963659425567798 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1633787963659425567798 : Int) * 1099511627776 ≤ (75710596936 : Int) * 23726782459454712783899 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G003082P04AtanRatio) = N3.frac (75710596936) 1099511627776 := root129_rup_cert (75710596936 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P04AtanUp = N3.frac (9463824617) (137438953472) := by simp only [q11EdgeS005G003082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (75710596936 : Int) * 137438953472 = (9463824617 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G003082P04AtanRatio) = q11EdgeS005G003082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G003082P04AtanH0 : Rat := ((198519877173284356646185413258623727286740585892119365429025359532422792705416451521501992144715076498133943510869154067177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G003082P04AtanH1 : Rat := ((164004679292919557787457849454250436673017570364268121772921425632564565819164557659456017983155157 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G003082P04AtanH2 : Rat := ((135588155994894795476416894996246006062212227835574648679747286966286952877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G003082P04AtanH3 : Rat := ((16017460772201186088943619620139609385881483206311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G003082P04AtanH4 : Rat := ((13246595165366634639219911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G003082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P04AtanP1 : Rat := ((5732094488254031394225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G003082P04AtanP2 : Rat := ((32856907222272246053296687012851897363350625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G003082P04AtanP3 : Rat := ((188338896789860818389076984492470757096252068754503560686275140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G003082P04AtanP4 : Rat := ((1079576352213006083913523942756029849134094419206489110933918329596848746794926687890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G003082P04AtanP5 : Rat := ((6188233658169565061436185660602826058496247544806327980910149836342087928782677503336707136056516893056640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G003082P04AtanP6 : Rat := ((35471540044021845681990627862904580031357994677882848817633123754743818846366158437354146655860992342561798953099818639863525390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G003082P04AtanH6_exact : hsum (-q11EdgeS005G003082P04AtanDown ^ 2) 6 0 = q11EdgeS005G003082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G003082P04AtanDown = N3.frac (75710596935) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75710596935 : Int) * (75710596935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5732094488254031394225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P04AtanDown ^ 2) = (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) := pow_two q11EdgeS005G003082P04AtanDown
  have hBridge8 : (q11EdgeS005G003082P04AtanDown ^ 2) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P04AtanDown ^ 2)) = N3.frac (-5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G003082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G003082P04AtanH5_exact : hsum (-q11EdgeS005G003082P04AtanDown ^ 2) 5 1 = q11EdgeS005G003082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G003082P04AtanDown = N3.frac (75710596935) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75710596935 : Int) * (75710596935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5732094488254031394225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P04AtanDown ^ 2) = (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) := pow_two q11EdgeS005G003082P04AtanDown
  have hBridge8 : (q11EdgeS005G003082P04AtanDown ^ 2) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P04AtanDown ^ 2)) = N3.frac (-5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5732094488254031394225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH6)) = q11EdgeS005G003082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P04AtanDown ^ 2) 5 0 q11EdgeS005G003082P04AtanH6 q11EdgeS005G003082P04AtanH5 q11EdgeS005G003082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e83d70090e11bbf7 : q11EdgeS005G003082P04AtanH4 = N3.frac (13246595165366634639219911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P04AtanH4_exact : hsum (-q11EdgeS005G003082P04AtanDown ^ 2) 4 2 = q11EdgeS005G003082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G003082P04AtanDown = N3.frac (75710596935) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75710596935 : Int) * (75710596935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5732094488254031394225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P04AtanDown ^ 2) = (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) := pow_two q11EdgeS005G003082P04AtanDown
  have hBridge8 : (q11EdgeS005G003082P04AtanDown ^ 2) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P04AtanDown ^ 2)) = N3.frac (-5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P04AtanH4 = N3.frac (13246595165366634639219911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e83d70090e11bbf7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5732094488254031394225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5732094488254031394225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH5) = N3.frac (-5732094488254031394225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5732094488254031394225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13246595165366634639219911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH5)) = N3.frac (13246595165366634639219911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13246595165366634639219911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13246595165366634639219911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH5)) = q11EdgeS005G003082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P04AtanDown ^ 2) 4 1 q11EdgeS005G003082P04AtanH5 q11EdgeS005G003082P04AtanH4 q11EdgeS005G003082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_38642066850b097e : q11EdgeS005G003082P04AtanH3 = N3.frac (16017460772201186088943619620139609385881483206311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P04AtanH3_exact : hsum (-q11EdgeS005G003082P04AtanDown ^ 2) 3 3 = q11EdgeS005G003082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G003082P04AtanDown = N3.frac (75710596935) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75710596935 : Int) * (75710596935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5732094488254031394225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P04AtanDown ^ 2) = (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) := pow_two q11EdgeS005G003082P04AtanDown
  have hBridge8 : (q11EdgeS005G003082P04AtanDown ^ 2) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P04AtanDown ^ 2)) = N3.frac (-5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P04AtanH3 = N3.frac (16017460772201186088943619620139609385881483206311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38642066850b097e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P04AtanH4 = N3.frac (13246595165366634639219911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e83d70090e11bbf7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5732094488254031394225 : Int) * (13246595165366634639219911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8436748348392287328130505677071975761967823775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH4) = N3.frac (-8436748348392287328130505677071975761967823775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8436748348392287328130505677071975761967823775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16017460772201186088943619620139609385881483206311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH4)) = N3.frac (16017460772201186088943619620139609385881483206311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16017460772201186088943619620139609385881483206311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16017460772201186088943619620139609385881483206311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH4)) = q11EdgeS005G003082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P04AtanDown ^ 2) 3 2 q11EdgeS005G003082P04AtanH4 q11EdgeS005G003082P04AtanH3 q11EdgeS005G003082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9391e930b9ae7f39 : q11EdgeS005G003082P04AtanH2 = N3.frac (135588155994894795476416894996246006062212227835574648679747286966286952877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P04AtanH2_exact : hsum (-q11EdgeS005G003082P04AtanDown ^ 2) 2 4 = q11EdgeS005G003082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G003082P04AtanDown = N3.frac (75710596935) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75710596935 : Int) * (75710596935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5732094488254031394225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P04AtanDown ^ 2) = (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) := pow_two q11EdgeS005G003082P04AtanDown
  have hBridge8 : (q11EdgeS005G003082P04AtanDown ^ 2) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P04AtanDown ^ 2)) = N3.frac (-5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P04AtanH2 = N3.frac (135588155994894795476416894996246006062212227835574648679747286966286952877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9391e930b9ae7f39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P04AtanH3 = N3.frac (16017460772201186088943619620139609385881483206311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_38642066850b097e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5732094488254031394225 : Int) * (16017460772201186088943619620139609385881483206311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-91813598608159580299402512191743931300806444769602219123278106648953975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH3) = N3.frac (-91813598608159580299402512191743931300806444769602219123278106648953975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-91813598608159580299402512191743931300806444769602219123278106648953975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135588155994894795476416894996246006062212227835574648679747286966286952877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH3)) = N3.frac (135588155994894795476416894996246006062212227835574648679747286966286952877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135588155994894795476416894996246006062212227835574648679747286966286952877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135588155994894795476416894996246006062212227835574648679747286966286952877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH3)) = q11EdgeS005G003082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P04AtanDown ^ 2) 2 3 q11EdgeS005G003082P04AtanH3 q11EdgeS005G003082P04AtanH2 q11EdgeS005G003082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9e37208b345febbb : q11EdgeS005G003082P04AtanH1 = N3.frac (164004679292919557787457849454250436673017570364268121772921425632564565819164557659456017983155157) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P04AtanH1_exact : hsum (-q11EdgeS005G003082P04AtanDown ^ 2) 1 5 = q11EdgeS005G003082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G003082P04AtanDown = N3.frac (75710596935) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75710596935 : Int) * (75710596935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5732094488254031394225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P04AtanDown ^ 2) = (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) := pow_two q11EdgeS005G003082P04AtanDown
  have hBridge8 : (q11EdgeS005G003082P04AtanDown ^ 2) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P04AtanDown ^ 2)) = N3.frac (-5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P04AtanH1 = N3.frac (164004679292919557787457849454250436673017570364268121772921425632564565819164557659456017983155157) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9e37208b345febbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P04AtanH2 = N3.frac (135588155994894795476416894996246006062212227835574648679747286966286952877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9391e930b9ae7f39
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5732094488254031394225 : Int) * (135588155994894795476416894996246006062212227835574648679747286966286952877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-155440824330172852319607306935025383796892619064713837666926056582117688648254897437354236987065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH2) = N3.frac (-155440824330172852319607306935025383796892619064713837666926056582117688648254897437354236987065) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-155440824330172852319607306935025383796892619064713837666926056582117688648254897437354236987065 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164004679292919557787457849454250436673017570364268121772921425632564565819164557659456017983155157 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH2)) = N3.frac (164004679292919557787457849454250436673017570364268121772921425632564565819164557659456017983155157) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164004679292919557787457849454250436673017570364268121772921425632564565819164557659456017983155157 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164004679292919557787457849454250436673017570364268121772921425632564565819164557659456017983155157 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH2)) = q11EdgeS005G003082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P04AtanDown ^ 2) 1 4 q11EdgeS005G003082P04AtanH2 q11EdgeS005G003082P04AtanH1 q11EdgeS005G003082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_93e90bcc60397d24 : q11EdgeS005G003082P04AtanH0 = N3.frac (198519877173284356646185413258623727286740585892119365429025359532422792705416451521501992144715076498133943510869154067177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P04AtanH0_exact : hsum (-q11EdgeS005G003082P04AtanDown ^ 2) 0 6 = q11EdgeS005G003082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G003082P04AtanDown = N3.frac (75710596935) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75710596935 : Int) * (75710596935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5732094488254031394225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P04AtanDown ^ 2) = (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) := pow_two q11EdgeS005G003082P04AtanDown
  have hBridge8 : (q11EdgeS005G003082P04AtanDown ^ 2) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P04AtanDown ^ 2)) = N3.frac (-5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P04AtanH0 = N3.frac (198519877173284356646185413258623727286740585892119365429025359532422792705416451521501992144715076498133943510869154067177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93e90bcc60397d24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P04AtanH1 = N3.frac (164004679292919557787457849454250436673017570364268121772921425632564565819164557659456017983155157) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9e37208b345febbb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5732094488254031394225 : Int) * (164004679292919557787457849454250436673017570364268121772921425632564565819164557659456017983155157 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-313363439407604757320362985608187036646760155730845058935410921207074189880320464980700057855536522430600731032402922775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH1) = N3.frac (-313363439407604757320362985608187036646760155730845058935410921207074189880320464980700057855536522430600731032402922775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-313363439407604757320362985608187036646760155730845058935410921207074189880320464980700057855536522430600731032402922775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198519877173284356646185413258623727286740585892119365429025359532422792705416451521501992144715076498133943510869154067177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH1)) = N3.frac (198519877173284356646185413258623727286740585892119365429025359532422792705416451521501992144715076498133943510869154067177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198519877173284356646185413258623727286740585892119365429025359532422792705416451521501992144715076498133943510869154067177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198519877173284356646185413258623727286740585892119365429025359532422792705416451521501992144715076498133943510869154067177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P04AtanDown ^ 2)) * q11EdgeS005G003082P04AtanH1)) = q11EdgeS005G003082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P04AtanDown ^ 2) 0 5 q11EdgeS005G003082P04AtanH1 q11EdgeS005G003082P04AtanH0 q11EdgeS005G003082P04AtanH1_exact hBridge33
theorem q11EdgeS005G003082P04AtanP0_exact : (q11EdgeS005G003082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G003082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a06ea469d3861142 : q11EdgeS005G003082P04AtanP1 = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P04AtanP1_exact : (q11EdgeS005G003082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G003082P04AtanP1 = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a06ea469d3861142
  have hBridge2 : q11EdgeS005G003082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P04AtanDown = N3.frac (75710596935) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75710596935 : Int) * (75710596935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5732094488254031394225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P04AtanDown ^ 2) = (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) := pow_two q11EdgeS005G003082P04AtanDown
  have hBridge10 : (q11EdgeS005G003082P04AtanDown ^ 2) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5732094488254031394225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5732094488254031394225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P04AtanP0 * (q11EdgeS005G003082P04AtanDown ^ 2)) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5732094488254031394225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5732094488254031394225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P04AtanP0 * (q11EdgeS005G003082P04AtanDown ^ 2)) = q11EdgeS005G003082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P04AtanDown ^ 2) 0 q11EdgeS005G003082P04AtanP0 q11EdgeS005G003082P04AtanP1 q11EdgeS005G003082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_83d8e59132fd2d95 : q11EdgeS005G003082P04AtanP2 = N3.frac (32856907222272246053296687012851897363350625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P04AtanP2_exact : (q11EdgeS005G003082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G003082P04AtanP2 = N3.frac (32856907222272246053296687012851897363350625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_83d8e59132fd2d95
  have hBridge2 : q11EdgeS005G003082P04AtanP1 = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a06ea469d3861142
  have hBridge3 : q11EdgeS005G003082P04AtanDown = N3.frac (75710596935) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75710596935 : Int) * (75710596935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5732094488254031394225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P04AtanDown ^ 2) = (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) := pow_two q11EdgeS005G003082P04AtanDown
  have hBridge10 : (q11EdgeS005G003082P04AtanDown ^ 2) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5732094488254031394225 : Int) * (5732094488254031394225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (32856907222272246053296687012851897363350625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P04AtanP1 * (q11EdgeS005G003082P04AtanDown ^ 2)) = N3.frac (32856907222272246053296687012851897363350625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32856907222272246053296687012851897363350625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (32856907222272246053296687012851897363350625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P04AtanP1 * (q11EdgeS005G003082P04AtanDown ^ 2)) = q11EdgeS005G003082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P04AtanDown ^ 2) 1 q11EdgeS005G003082P04AtanP1 q11EdgeS005G003082P04AtanP2 q11EdgeS005G003082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_03b31045c40d0ca8 : q11EdgeS005G003082P04AtanP3 = N3.frac (188338896789860818389076984492470757096252068754503560686275140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P04AtanP3_exact : (q11EdgeS005G003082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G003082P04AtanP3 = N3.frac (188338896789860818389076984492470757096252068754503560686275140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03b31045c40d0ca8
  have hBridge2 : q11EdgeS005G003082P04AtanP2 = N3.frac (32856907222272246053296687012851897363350625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_83d8e59132fd2d95
  have hBridge3 : q11EdgeS005G003082P04AtanDown = N3.frac (75710596935) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75710596935 : Int) * (75710596935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5732094488254031394225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P04AtanDown ^ 2) = (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) := pow_two q11EdgeS005G003082P04AtanDown
  have hBridge10 : (q11EdgeS005G003082P04AtanDown ^ 2) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32856907222272246053296687012851897363350625 : Int) * (5732094488254031394225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (188338896789860818389076984492470757096252068754503560686275140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P04AtanP2 * (q11EdgeS005G003082P04AtanDown ^ 2)) = N3.frac (188338896789860818389076984492470757096252068754503560686275140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188338896789860818389076984492470757096252068754503560686275140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (188338896789860818389076984492470757096252068754503560686275140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P04AtanP2 * (q11EdgeS005G003082P04AtanDown ^ 2)) = q11EdgeS005G003082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P04AtanDown ^ 2) 2 q11EdgeS005G003082P04AtanP2 q11EdgeS005G003082P04AtanP3 q11EdgeS005G003082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c103c4fd619290ca : q11EdgeS005G003082P04AtanP4 = N3.frac (1079576352213006083913523942756029849134094419206489110933918329596848746794926687890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P04AtanP4_exact : (q11EdgeS005G003082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G003082P04AtanP4 = N3.frac (1079576352213006083913523942756029849134094419206489110933918329596848746794926687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c103c4fd619290ca
  have hBridge2 : q11EdgeS005G003082P04AtanP3 = N3.frac (188338896789860818389076984492470757096252068754503560686275140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03b31045c40d0ca8
  have hBridge3 : q11EdgeS005G003082P04AtanDown = N3.frac (75710596935) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75710596935 : Int) * (75710596935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5732094488254031394225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P04AtanDown ^ 2) = (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) := pow_two q11EdgeS005G003082P04AtanDown
  have hBridge10 : (q11EdgeS005G003082P04AtanDown ^ 2) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (188338896789860818389076984492470757096252068754503560686275140625 : Int) * (5732094488254031394225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1079576352213006083913523942756029849134094419206489110933918329596848746794926687890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P04AtanP3 * (q11EdgeS005G003082P04AtanDown ^ 2)) = N3.frac (1079576352213006083913523942756029849134094419206489110933918329596848746794926687890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1079576352213006083913523942756029849134094419206489110933918329596848746794926687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1079576352213006083913523942756029849134094419206489110933918329596848746794926687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P04AtanP3 * (q11EdgeS005G003082P04AtanDown ^ 2)) = q11EdgeS005G003082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P04AtanDown ^ 2) 3 q11EdgeS005G003082P04AtanP3 q11EdgeS005G003082P04AtanP4 q11EdgeS005G003082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_13ef7f45a6664d61 : q11EdgeS005G003082P04AtanP5 = N3.frac (6188233658169565061436185660602826058496247544806327980910149836342087928782677503336707136056516893056640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P04AtanP5_exact : (q11EdgeS005G003082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G003082P04AtanP5 = N3.frac (6188233658169565061436185660602826058496247544806327980910149836342087928782677503336707136056516893056640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_13ef7f45a6664d61
  have hBridge2 : q11EdgeS005G003082P04AtanP4 = N3.frac (1079576352213006083913523942756029849134094419206489110933918329596848746794926687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c103c4fd619290ca
  have hBridge3 : q11EdgeS005G003082P04AtanDown = N3.frac (75710596935) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75710596935 : Int) * (75710596935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5732094488254031394225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P04AtanDown ^ 2) = (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) := pow_two q11EdgeS005G003082P04AtanDown
  have hBridge10 : (q11EdgeS005G003082P04AtanDown ^ 2) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1079576352213006083913523942756029849134094419206489110933918329596848746794926687890625 : Int) * (5732094488254031394225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6188233658169565061436185660602826058496247544806327980910149836342087928782677503336707136056516893056640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P04AtanP4 * (q11EdgeS005G003082P04AtanDown ^ 2)) = N3.frac (6188233658169565061436185660602826058496247544806327980910149836342087928782677503336707136056516893056640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6188233658169565061436185660602826058496247544806327980910149836342087928782677503336707136056516893056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6188233658169565061436185660602826058496247544806327980910149836342087928782677503336707136056516893056640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P04AtanP4 * (q11EdgeS005G003082P04AtanDown ^ 2)) = q11EdgeS005G003082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P04AtanDown ^ 2) 4 q11EdgeS005G003082P04AtanP4 q11EdgeS005G003082P04AtanP5 q11EdgeS005G003082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b61d15d639e9ac80 : q11EdgeS005G003082P04AtanP6 = N3.frac (35471540044021845681990627862904580031357994677882848817633123754743818846366158437354146655860992342561798953099818639863525390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P04AtanP6_exact : (q11EdgeS005G003082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G003082P04AtanP6 = N3.frac (35471540044021845681990627862904580031357994677882848817633123754743818846366158437354146655860992342561798953099818639863525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b61d15d639e9ac80
  have hBridge2 : q11EdgeS005G003082P04AtanP5 = N3.frac (6188233658169565061436185660602826058496247544806327980910149836342087928782677503336707136056516893056640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_13ef7f45a6664d61
  have hBridge3 : q11EdgeS005G003082P04AtanDown = N3.frac (75710596935) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75710596935 : Int) * (75710596935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5732094488254031394225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P04AtanDown ^ 2) = (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanDown) := pow_two q11EdgeS005G003082P04AtanDown
  have hBridge10 : (q11EdgeS005G003082P04AtanDown ^ 2) = N3.frac (5732094488254031394225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6188233658169565061436185660602826058496247544806327980910149836342087928782677503336707136056516893056640625 : Int) * (5732094488254031394225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (35471540044021845681990627862904580031357994677882848817633123754743818846366158437354146655860992342561798953099818639863525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P04AtanP5 * (q11EdgeS005G003082P04AtanDown ^ 2)) = N3.frac (35471540044021845681990627862904580031357994677882848817633123754743818846366158437354146655860992342561798953099818639863525390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35471540044021845681990627862904580031357994677882848817633123754743818846366158437354146655860992342561798953099818639863525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (35471540044021845681990627862904580031357994677882848817633123754743818846366158437354146655860992342561798953099818639863525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P04AtanP5 * (q11EdgeS005G003082P04AtanDown ^ 2)) = q11EdgeS005G003082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P04AtanDown ^ 2) 5 q11EdgeS005G003082P04AtanP5 q11EdgeS005G003082P04AtanP6 q11EdgeS005G003082P04AtanP5_exact hBridge19
def q11EdgeS005G003082P04AtanSeries : QI := ⟨((236212933777812780018095362665638258736476739904821897303469865510948553550037224819855254322283373814728717068190615975759098132107988723758157151537750671685 : Rat) / (1001 * 2 ^ 520)), ((236212933780938063894968195133368911213742344073037200461876046680741570796486230189405520130300074953759050697862584803753729625008363250736440418290968231611 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G003082P04AtanShifted : QI := ⟨((872243818276144288169418393440037951037871886046530011429439283685901973088786845141318851787773692311210163139203767448413367264591259467118506132864711062423614511451118857 : Rat) / (477313995361328125 * 2 ^ 520)), ((174448763655526907930696562417620515035113253315392307948391054744527000071615833682315801890920677411170643880608605017160011127703084914246785373239190127767372257335514059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G003082P04AtanPositive : QI := ⟨((872243818276144288169418393440037951037871886046530011429439283685901973088786845141318851787773692311210163139203767448413367264591259467118506132864711062423614511451118857 : Rat) / (477313995361328125 * 2 ^ 520)), ((174448763655526907930696562417620515035113253315392307948391054744527000071615833682315801890920677411170643880608605017160011127703084914246785373239190127767372257335514059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G003082P04AtanValue : QI := ⟨((585377213463 : Rat) / 1099511627776), ((585377213465 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1688b37b68667864 : q11EdgeS005G003082P04AtanSeries.lo = N3.frac (236212933777812780018095362665638258736476739904821897303469865510948553550037224819855254322283373814728717068190615975759098132107988723758157151537750671685) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_07b7dbe37dc33a44 : q11EdgeS005G003082P04AtanSeries.hi = N3.frac (236212933780938063894968195133368911213742344073037200461876046680741570796486230189405520130300074953759050697862584803753729625008363250736440418290968231611) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P04AtanSeries_exact : atser q11EdgeS005G003082P04AtanRatio = q11EdgeS005G003082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G003082P04AtanRatio q11EdgeS005G003082P04AtanDown q11EdgeS005G003082P04AtanUp q11EdgeS005G003082P04AtanH0 q11EdgeS005G003082P04AtanP6 q11EdgeS005G003082P04AtanSeries
    q11EdgeS005G003082P04AtanDown_exact q11EdgeS005G003082P04AtanUp_exact q11EdgeS005G003082P04AtanH0_exact q11EdgeS005G003082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P04AtanDown = N3.frac (75710596935) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P04AtanUp = N3.frac (9463824617) (137438953472) := by simp only [q11EdgeS005G003082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P04AtanH0 = N3.frac (198519877173284356646185413258623727286740585892119365429025359532422792705416451521501992144715076498133943510869154067177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93e90bcc60397d24
  have hBridge7 : q11EdgeS005G003082P04AtanP6 = N3.frac (35471540044021845681990627862904580031357994677882848817633123754743818846366158437354146655860992342561798953099818639863525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b61d15d639e9ac80
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (75710596935 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G003082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (75710596935 : Int) * (198519877173284356646185413258623727286740585892119365429025359532422792705416451521501992144715076498133943510869154067177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (15030058404252239076180132228500065929433777668383996668904912345452722122526843152462404813068059347167910276793473315104453760302495 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanH0) = N3.frac (15030058404252239076180132228500065929433777668383996668904912345452722122526843152462404813068059347167910276793473315104453760302495) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (75710596935 : Int) * (35471540044021845681990627862904580031357994677882848817633123754743818846366158437354146655860992342561798953099818639863525390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2685571470936650114763962614575949097119594795747063525981362753300383062859884910874869245312769746636817805866645337864307294257747802734375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanP6) = N3.frac (2685571470936650114763962614575949097119594795747063525981362753300383062859884910874869245312769746636817805866645337864307294257747802734375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2685571470936650114763962614575949097119594795747063525981362753300383062859884910874869245312769746636817805866645337864307294257747802734375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2685571470936650114763962614575949097119594795747063525981362753300383062859884910874869245312769746636817805866645337864307294257747802734375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanP6) / (13 : Rat)) = N3.frac (2685571470936650114763962614575949097119594795747063525981362753300383062859884910874869245312769746636817805866645337864307294257747802734375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((15030058404252239076180132228500065929433777668383996668904912345452722122526843152462404813068059347167910276793473315104453760302495 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2685571470936650114763962614575949097119594795747063525981362753300383062859884910874869245312769746636817805866645337864307294257747802734375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (236212933777812780018095362665638258736476739904821897303469865510948553550037224819855254322283373814728717068190615975759098132107988723758157151537750671685 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanH0) - ((q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanP6) / (13 : Rat))) = N3.frac (236212933777812780018095362665638258736476739904821897303469865510948553550037224819855254322283373814728717068190615975759098132107988723758157151537750671685) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((15030058404252239076180132228500065929433777668383996668904912345452722122526843152462404813068059347167910276793473315104453760302495 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2685571470936650114763962614575949097119594795747063525981362753300383062859884910874869245312769746636817805866645337864307294257747802734375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (236212933777813193596101886909755932386719384600982853721068410558731554679901233078846934744559648544592495234731598045701201595490019827081472844699371765435 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanH0) + ((q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanP6) / (13 : Rat))) = N3.frac (236212933777813193596101886909755932386719384600982853721068410558731554679901233078846934744559648544592495234731598045701201595490019827081472844699371765435) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((9463824617 : Int) * 1099511627776 - (75710596935 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G003082P04AtanUp - q11EdgeS005G003082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((236212933777813193596101886909755932386719384600982853721068410558731554679901233078846934744559648544592495234731598045701201595490019827081472844699371765435 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (236212933780938063894968195133368911213742344073037200461876046680741570796486230189405520130300074953759050697862584803753729625008363250736440418290968231611 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanH0) + ((q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P04AtanUp - q11EdgeS005G003082P04AtanDown)) = N3.frac (236212933780938063894968195133368911213742344073037200461876046680741570796486230189405520130300074953759050697862584803753729625008363250736440418290968231611) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G003082P04AtanSeries.lo = N3.frac (236212933777812780018095362665638258736476739904821897303469865510948553550037224819855254322283373814728717068190615975759098132107988723758157151537750671685) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1688b37b68667864
  have hBridge52 : q11EdgeS005G003082P04AtanSeries.hi = N3.frac (236212933780938063894968195133368911213742344073037200461876046680741570796486230189405520130300074953759050697862584803753729625008363250736440418290968231611) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07b7dbe37dc33a44
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (236212933777812780018095362665638258736476739904821897303469865510948553550037224819855254322283373814728717068190615975759098132107988723758157151537750671685 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (236212933777812780018095362665638258736476739904821897303469865510948553550037224819855254322283373814728717068190615975759098132107988723758157151537750671685 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanH0) - ((q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanP6) / (13 : Rat))) = q11EdgeS005G003082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (236212933780938063894968195133368911213742344073037200461876046680741570796486230189405520130300074953759050697862584803753729625008363250736440418290968231611 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (236212933780938063894968195133368911213742344073037200461876046680741570796486230189405520130300074953759050697862584803753729625008363250736440418290968231611 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanH0) + ((q11EdgeS005G003082P04AtanDown * q11EdgeS005G003082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P04AtanUp - q11EdgeS005G003082P04AtanDown)) = q11EdgeS005G003082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_11dcb779e943fd08 : q11EdgeS005G003082P04AtanShifted.lo = N3.frac (872243818276144288169418393440037951037871886046530011429439283685901973088786845141318851787773692311210163139203767448413367264591259467118506132864711062423614511451118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af06212ca1fbc293 : q11EdgeS005G003082P04AtanShifted.hi = N3.frac (174448763655526907930696562417620515035113253315392307948391054744527000071615833682315801890920677411170643880608605017160011127703084914246785373239190127767372257335514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P04AtanShifted_exact : atanS q11EdgeS005G003082P04AtanReduced = q11EdgeS005G003082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G003082P04AtanReduced q11EdgeS005G003082P04AtanRatio q11EdgeS005G003082P04AtanIndex q11EdgeS005G003082P04AtanSeries q11EdgeS005G003082P04AtanShifted
    q11EdgeS005G003082P04AtanIndex_exact q11EdgeS005G003082P04AtanRatio_exact q11EdgeS005G003082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P04AtanSeries.lo = N3.frac (236212933777812780018095362665638258736476739904821897303469865510948553550037224819855254322283373814728717068190615975759098132107988723758157151537750671685) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1688b37b68667864
  have hBridge9 : q11EdgeS005G003082P04AtanSeries.hi = N3.frac (236212933780938063894968195133368911213742344073037200461876046680741570796486230189405520130300074953759050697862584803753729625008363250736440418290968231611) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07b7dbe37dc33a44
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (236212933777812780018095362665638258736476739904821897303469865510948553550037224819855254322283373814728717068190615975759098132107988723758157151537750671685 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (872243818276144288169418393440037951037871886046530011429439283685901973088786845141318851787773692311210163139203767448413367264591259467118506132864711062423614511451118857 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G003082P04AtanSeries.lo) = N3.frac (872243818276144288169418393440037951037871886046530011429439283685901973088786845141318851787773692311210163139203767448413367264591259467118506132864711062423614511451118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (236212933780938063894968195133368911213742344073037200461876046680741570796486230189405520130300074953759050697862584803753729625008363250736440418290968231611 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (174448763655526907930696562417620515035113253315392307948391054744527000071615833682315801890920677411170643880608605017160011127703084914246785373239190127767372257335514059 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G003082P04AtanSeries.hi) = N3.frac (174448763655526907930696562417620515035113253315392307948391054744527000071615833682315801890920677411170643880608605017160011127703084914246785373239190127767372257335514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G003082P04AtanShifted.lo = N3.frac (872243818276144288169418393440037951037871886046530011429439283685901973088786845141318851787773692311210163139203767448413367264591259467118506132864711062423614511451118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11dcb779e943fd08
  have hBridge21 : q11EdgeS005G003082P04AtanShifted.hi = N3.frac (174448763655526907930696562417620515035113253315392307948391054744527000071615833682315801890920677411170643880608605017160011127703084914246785373239190127767372257335514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af06212ca1fbc293
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (872243818276144288169418393440037951037871886046530011429439283685901973088786845141318851787773692311210163139203767448413367264591259467118506132864711062423614511451118857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (872243818276144288169418393440037951037871886046530011429439283685901973088786845141318851787773692311210163139203767448413367264591259467118506132864711062423614511451118857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G003082P04AtanSeries.lo) = q11EdgeS005G003082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (174448763655526907930696562417620515035113253315392307948391054744527000071615833682315801890920677411170643880608605017160011127703084914246785373239190127767372257335514059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (174448763655526907930696562417620515035113253315392307948391054744527000071615833682315801890920677411170643880608605017160011127703084914246785373239190127767372257335514059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G003082P04AtanSeries.hi) = q11EdgeS005G003082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G003082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_36f6a487add13e08 : q11EdgeS005G003082P04AtanPositive.lo = N3.frac (872243818276144288169418393440037951037871886046530011429439283685901973088786845141318851787773692311210163139203767448413367264591259467118506132864711062423614511451118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b505540f86dc1df : q11EdgeS005G003082P04AtanPositive.hi = N3.frac (174448763655526907930696562417620515035113253315392307948391054744527000071615833682315801890920677411170643880608605017160011127703084914246785373239190127767372257335514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G003082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P04AtanPositive_exact : atanP q11EdgeS005G003082P04AtanMagnitude = q11EdgeS005G003082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082P04AtanMagnitude q11EdgeS005G003082P04AtanReduced q11EdgeS005G003082P04AtanShifted q11EdgeS005G003082P04AtanPositive
    q11EdgeS005G003082P04AtanReduced_exact q11EdgeS005G003082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P04AtanMagnitude = N3.frac (5398871677354712783899) (9163955391050000000000) := by simp only [q11EdgeS005G003082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (5398871677354712783899 : Int) * 1 ≤ (1 : Int) * 9163955391050000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G003082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P04AtanShifted.lo = N3.frac (872243818276144288169418393440037951037871886046530011429439283685901973088786845141318851787773692311210163139203767448413367264591259467118506132864711062423614511451118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11dcb779e943fd08
  have hBridge10 : q11EdgeS005G003082P04AtanShifted.hi = N3.frac (174448763655526907930696562417620515035113253315392307948391054744527000071615833682315801890920677411170643880608605017160011127703084914246785373239190127767372257335514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af06212ca1fbc293
  have hBridge11 : q11EdgeS005G003082P04AtanPositive.lo = N3.frac (872243818276144288169418393440037951037871886046530011429439283685901973088786845141318851787773692311210163139203767448413367264591259467118506132864711062423614511451118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36f6a487add13e08
  have hBridge12 : q11EdgeS005G003082P04AtanPositive.hi = N3.frac (174448763655526907930696562417620515035113253315392307948391054744527000071615833682315801890920677411170643880608605017160011127703084914246785373239190127767372257335514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b505540f86dc1df
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (872243818276144288169418393440037951037871886046530011429439283685901973088786845141318851787773692311210163139203767448413367264591259467118506132864711062423614511451118857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (872243818276144288169418393440037951037871886046530011429439283685901973088786845141318851787773692311210163139203767448413367264591259467118506132864711062423614511451118857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G003082P04AtanShifted.lo = q11EdgeS005G003082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (174448763655526907930696562417620515035113253315392307948391054744527000071615833682315801890920677411170643880608605017160011127703084914246785373239190127767372257335514059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (174448763655526907930696562417620515035113253315392307948391054744527000071615833682315801890920677411170643880608605017160011127703084914246785373239190127767372257335514059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G003082P04AtanShifted.hi = q11EdgeS005G003082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G003082P04AtanValue_exact : atanI q11EdgeS005G003082P04AtanArgument = q11EdgeS005G003082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G003082P04AtanArgument q11EdgeS005G003082P04AtanMagnitude q11EdgeS005G003082P04AtanPositive q11EdgeS005G003082P04AtanValue
    q11EdgeS005G003082P04AtanMagnitude_exact q11EdgeS005G003082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P04AtanArgument = N3.frac (5398871677354712783899) (9163955391050000000000) := by simp only [q11EdgeS005G003082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9163955391050000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9163955391050000000000 ≤ (5398871677354712783899 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G003082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P04AtanPositive.lo = N3.frac (872243818276144288169418393440037951037871886046530011429439283685901973088786845141318851787773692311210163139203767448413367264591259467118506132864711062423614511451118857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_36f6a487add13e08
  have hBridge10 : q11EdgeS005G003082P04AtanPositive.hi = N3.frac (174448763655526907930696562417620515035113253315392307948391054744527000071615833682315801890920677411170643880608605017160011127703084914246785373239190127767372257335514059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b505540f86dc1df
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (585377213463 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (872243818276144288169418393440037951037871886046530011429439283685901973088786845141318851787773692311210163139203767448413367264591259467118506132864711062423614511451118857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 944258579392143669877365496988296195857482155286717141200691001506797372530400290196609887729119002291824130693480632893252298245607632344020788967274195147154686316518572032 rfl
  have hInt13 : (872243818276144288169418393440037951037871886046530011429439283685901973088786845141318851787773692311210163139203767448413367264591259467118506132864711062423614511451118857 : Int) * 1099511627776 < ((585377213463 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 694073419859875336064235946273917179826947188757836785935696328225317592570139324522466793479996028362194654712363182646860938655608006879170139091208492852845313683481427967 rfl
  have hBridge14 : (rdn q11EdgeS005G003082P04AtanPositive.lo) = N3.frac (585377213463) 1099511627776 := root129_rdn_cert (585377213463 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((585377213465 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (174448763655526907930696562417620515035113253315392307948391054744527000071615833682315801890920677411170643880608605017160011127703084914246785373239190127767372257335514059 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 188895083035878667222485642280810303359156961969609970676166503554896213178882040546371431315136684077452087476422901224110477550422952041792141312550640925114619584822902783 rfl
  have hInt17 : (174448763655526907930696562417620515035113253315392307948391054744527000071615833682315801890920677411170643880608605017160011127703084914246785373239190127767372257335514059 : Int) * 1099511627776 ≤ (585377213465 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 138771316814525133965834646371632371777728906839300814751110962391526779841225882397443904926686322053351669604745861883912169829820175802846044299145896674885380415177097216 rfl
  have hBridge18 : (rup q11EdgeS005G003082P04AtanPositive.hi) = N3.frac (585377213465) 1099511627776 := root129_rup_cert (585377213465 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G003082P04AtanValue.lo = N3.frac (585377213463) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G003082P04AtanValue.hi = N3.frac (585377213465) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (585377213463 : Int) * 1099511627776 = (585377213463 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G003082P04AtanPositive.lo) = q11EdgeS005G003082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (585377213465 : Int) * 1099511627776 = (585377213465 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G003082P04AtanPositive.hi) = q11EdgeS005G003082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G003082P04 : EV := ⟨⟨((118293183349 : Rat) / 1099511627776), ((118293183353 : Rat) / 1099511627776)⟩, ⟨((285630534547 : Rat) / 1099511627776), ((71407633637 : Rat) / 274877906944)⟩, ⟨((585377213463 : Rat) / 1099511627776), ((585377213465 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G003082P04AtU_exact : edge q11EdgeS005G003082P04U q11EdgeS005G003082Y = q11EdgeS005G003082P04 := by
  refine q11Edge082_exact q11EdgeS005G003082P04U q11EdgeS005G003082Y q11EdgeS005G003082P04LogArgument q11EdgeS005G003082P04AtanArgument q11EdgeS005G003082P04LogValue q11EdgeS005G003082P04AtanValue q11EdgeS005G003082P04
    q11EdgeS005G003082P04LogArgument_exact q11EdgeS005G003082P04AtanArgument_exact q11EdgeS005G003082P04LogValue_exact q11EdgeS005G003082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P04U = N3.frac (5398871677354712783899) (8202764188675058005000) := by simp only [q11EdgeS005G003082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 8202764188675058005000 ≤ (5398871677354712783899 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G003082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1640552837735011601 ≤ (1832791078210000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G003082P04LogValue.lo = N3.frac (285630534547) (549755813888) := by simp only [q11EdgeS005G003082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G003082P04LogValue.hi = N3.frac (71407633637) (137438953472) := by simp only [q11EdgeS005G003082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (285630534547 : Int) * (1099511627776 : Int) = (285630534547 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P04LogValue.lo) = N3.frac (285630534547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (71407633637 : Int) * (274877906944 : Int) = (71407633637 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P04LogValue.hi) = N3.frac (71407633637) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G003082P04AtanValue.lo = N3.frac (585377213463) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G003082P04AtanValue.hi = N3.frac (585377213465) (1099511627776) := by simp only [q11EdgeS005G003082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((285630534547 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-813881093229 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P04LogValue.lo) - (1 : Rat)) = N3.frac (-813881093229) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (9019034605352793011808769146880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5398871677354712783899 : Int) * (-813881093229 : Int) * (9019034605352793011808769146880000 : Int) = (-4394039582968538603375020149119871 : Int) * 8202764188675058005000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4394039582968538603375020149119871) (9019034605352793011808769146880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1832791078210000000 : Int) * (585377213463 : Int) * (14092241570863739080951201792 : Int) = (8381829173612633577665859375 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G003082Y * q11EdgeS005G003082P04AtanValue.lo) = N3.frac (8381829173612633577665859375) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9019034605352793011808769146880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (9019034605352793011808769146880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-4394039582968538603375020149119871 : Int) * 14092241570863739080951201792 + (8381829173612633577665859375 : Int) * 9019034605352793011808769146880000) * (9019034605352793011808769146880000 : Int) = (970331088143546886331129850880129 : Int) * 9019034605352793011808769146880000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P04AtanValue.lo)) = N3.frac (970331088143546886331129850880129) (9019034605352793011808769146880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((71407633637 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-203470273307 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P04LogValue.hi) - (1 : Rat)) = N3.frac (-203470273307) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (5398871677354712783899 : Int) * (-203470273307 : Int) * (2254758651338198252952192286720000 : Int) = (-1098509895740784932924416359083993 : Int) * 8202764188675058005000 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1098509895740784932924416359083993) (2254758651338198252952192286720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1832791078210000000 : Int) * (585377213465 : Int) * (14092241570863739080951201792 : Int) = (8381829173641270938262890625 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G003082Y * q11EdgeS005G003082P04AtanValue.hi) = N3.frac (8381829173641270938262890625) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2254758651338198252952192286720000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-1098509895740784932924416359083993 : Int) * 14092241570863739080951201792 + (8381829173641270938262890625 : Int) * 2254758651338198252952192286720000) * (2254758651338198252952192286720000 : Int) = (242582772041818417197646140916007 : Int) * 2254758651338198252952192286720000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P04AtanValue.hi)) = N3.frac (242582772041818417197646140916007) (2254758651338198252952192286720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9019034605352793011808769146880000 : Nat) := by decide +kernel
  have hInt79 : (118293183349 : Int) * 9019034605352793011808769146880000 ≤ (970331088143546886331129850880129 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (970331088143546886331129850880129 : Int) * 1099511627776 < ((118293183349 : Int)+1) * 9019034605352793011808769146880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P04AtanValue.lo))) = N3.frac (118293183349) 1099511627776 := root129_rdn_cert (118293183349 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2254758651338198252952192286720000 : Nat) := by decide +kernel
  have hInt83 : ((118293183353 : Int)-1) * 2254758651338198252952192286720000 < (242582772041818417197646140916007 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (242582772041818417197646140916007 : Int) * 1099511627776 ≤ (118293183353 : Int) * 2254758651338198252952192286720000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P04AtanValue.hi))) = N3.frac (118293183353) 1099511627776 := root129_rup_cert (118293183353 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G003082P04.g.lo = N3.frac (118293183349) (1099511627776) := by simp only [q11EdgeS005G003082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (118293183349 : Int) * 1099511627776 = (118293183349 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P04AtanValue.lo))) = q11EdgeS005G003082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G003082P04.g.hi = N3.frac (118293183353) (1099511627776) := by simp only [q11EdgeS005G003082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (118293183353 : Int) * 1099511627776 = (118293183353 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P04AtanValue.hi))) = q11EdgeS005G003082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G003082P04.l.lo = N3.frac (285630534547) (1099511627776) := by simp only [q11EdgeS005G003082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (285630534547 : Int) * 1099511627776 = (285630534547 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P04LogValue.lo) = q11EdgeS005G003082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G003082P04.l.hi = N3.frac (71407633637) (274877906944) := by simp only [q11EdgeS005G003082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (71407633637 : Int) * 274877906944 = (71407633637 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P04LogValue.hi) = q11EdgeS005G003082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G003082P04.a.lo = N3.frac (585377213463) (1099511627776) := by simp only [q11EdgeS005G003082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (585377213463 : Int) * 1099511627776 = (585377213463 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G003082P04AtanValue.lo = q11EdgeS005G003082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G003082P04.a.hi = N3.frac (585377213465) (1099511627776) := by simp only [q11EdgeS005G003082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (585377213465 : Int) * 1099511627776 = (585377213465 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G003082P04AtanValue.hi = q11EdgeS005G003082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G003082P04_exact : edge (q11EdgeS005G003082X - pinnedEdge 4) q11EdgeS005G003082Y = q11EdgeS005G003082P04 := by
  rw [q11EdgeS005G003082P04U_exact]
  exact q11EdgeS005G003082P04AtU_exact

end Li2Lean.P0.Q11Data
end
