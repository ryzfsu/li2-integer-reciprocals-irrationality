/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G028.Coordinates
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

def q11EdgeS005G028082P05U : Rat := ((-6662063438417381314643 : Rat) / 8056904446368885402500)
def q11EdgeS005G028082P05LogArgument : Rat := ((68741620574499541398180622057081118966217449 : Rat) / 64913709257918715795069575470177587006250000)
def q11EdgeS005G028082P05AtanArgument : Rat := ((-6662063438417381314643 : Rat) / 4935436284362500000000)
theorem q11EdgeS005G028082P05U_exact : q11EdgeS005G028082X - pinnedEdge 5 = q11EdgeS005G028082P05U := by
  have hBridge1 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8056904446368885402500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((775455904310786825089 : Int) * 32 - (28 : Int) * 16113808892737770805000) * (8056904446368885402500 : Int) = (-6662063438417381314643 : Int) * 16113808892737770805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082X - pinnedEdge 5) = N3.frac (-6662063438417381314643) (8056904446368885402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G028082P05U = N3.frac (-6662063438417381314643) (8056904446368885402500) := by simp only [q11EdgeS005G028082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8056904446368885402500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8056904446368885402500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-6662063438417381314643 : Int) * 8056904446368885402500 = (-6662063438417381314643 : Int) * 8056904446368885402500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G028082X - pinnedEdge 5) = q11EdgeS005G028082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G028082P05LogArgument_exact : q11EdgeS005G028082P05U ^ 2 + q11EdgeS005G028082Y ^ 2 = q11EdgeS005G028082P05LogArgument := by
  have hBridge1 : q11EdgeS005G028082P05U = N3.frac (-6662063438417381314643) (8056904446368885402500) := by simp only [q11EdgeS005G028082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8056904446368885402500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8056904446368885402500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-6662063438417381314643 : Int) * (-6662063438417381314643 : Int) * (64913709257918715795069575470177587006250000 : Int) = (44383089257497621436149215807081118966217449 : Int) * 8056904446368885402500 * 8056904446368885402500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P05U * q11EdgeS005G028082P05U) = N3.frac (44383089257497621436149215807081118966217449) (64913709257918715795069575470177587006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P05U ^ 2) = (q11EdgeS005G028082P05U * q11EdgeS005G028082P05U) := pow_two q11EdgeS005G028082P05U
  have hBridge8 : (q11EdgeS005G028082P05U ^ 2) = N3.frac (44383089257497621436149215807081118966217449) (64913709257918715795069575470177587006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1974174513745000000 : Int) * (1974174513745000000 : Int) * (10386193481266994527211132075228413921 : Int) = (3897365010720307193925025000000000000 : Int) * 3222761778547554161 * 3222761778547554161 := by decide +kernel
  have hBridge14 : (q11EdgeS005G028082Y * q11EdgeS005G028082Y) = N3.frac (3897365010720307193925025000000000000) (10386193481266994527211132075228413921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G028082Y ^ 2) = (q11EdgeS005G028082Y * q11EdgeS005G028082Y) := pow_two q11EdgeS005G028082Y
  have hBridge16 : (q11EdgeS005G028082Y ^ 2) = N3.frac (3897365010720307193925025000000000000) (10386193481266994527211132075228413921) := hBridge15.trans hBridge14
  have hInt17 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((44383089257497621436149215807081118966217449 : Int) * 10386193481266994527211132075228413921 + (3897365010720307193925025000000000000 : Int) * 64913709257918715795069575470177587006250000) * (64913709257918715795069575470177587006250000 : Int) = (68741620574499541398180622057081118966217449 : Int) * 64913709257918715795069575470177587006250000 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G028082P05U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = N3.frac (68741620574499541398180622057081118966217449) (64913709257918715795069575470177587006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082P05LogArgument = N3.frac (68741620574499541398180622057081118966217449) (64913709257918715795069575470177587006250000) := by simp only [q11EdgeS005G028082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68741620574499541398180622057081118966217449 : Int) * 64913709257918715795069575470177587006250000 = (68741620574499541398180622057081118966217449 : Int) * 64913709257918715795069575470177587006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G028082P05U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = q11EdgeS005G028082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G028082P05AtanArgument_exact : q11EdgeS005G028082P05U / q11EdgeS005G028082Y = q11EdgeS005G028082P05AtanArgument := by
  have hBridge1 : q11EdgeS005G028082P05U = N3.frac (-6662063438417381314643) (8056904446368885402500) := by simp only [q11EdgeS005G028082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8056904446368885402500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4935436284362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1974174513745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-6662063438417381314643 : Int) * 3222761778547554161 * (4935436284362500000000 : Int) = (-6662063438417381314643 : Int) * 8056904446368885402500 * (1974174513745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P05U / q11EdgeS005G028082Y) = N3.frac (-6662063438417381314643) (4935436284362500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G028082P05AtanArgument = N3.frac (-6662063438417381314643) (4935436284362500000000) := by simp only [q11EdgeS005G028082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4935436284362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4935436284362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-6662063438417381314643 : Int) * 4935436284362500000000 = (-6662063438417381314643 : Int) * 4935436284362500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P05U / q11EdgeS005G028082Y) = q11EdgeS005G028082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G028082P05LogK : Int := 0
def q11EdgeS005G028082P05LogDown : Rat := ((582174489779 : Rat) / 549755813888)
def q11EdgeS005G028082P05LogUp : Rat := ((1164348979559 : Rat) / 1099511627776)
def q11EdgeS005G028082P05LogY : Rat := ((32418675891 : Rat) / 1131930303667)
theorem q11EdgeS005G028082P05LogK_exact : logRed q11EdgeS005G028082P05LogArgument = q11EdgeS005G028082P05LogK := by
  have hBridge1 : q11EdgeS005G028082P05LogArgument = N3.frac (68741620574499541398180622057081118966217449) (64913709257918715795069575470177587006250000) := by simp only [q11EdgeS005G028082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (64913709257918715795069575470177587006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-8403719965182374399711248736940609794344951 : Int) * 68741620574499541398180622057081118966217449 + (8899280843213290911130211076538327880932509 : Int) * 64913709257918715795069575470177587006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G028082P05LogArgument.num = (68741620574499541398180622057081118966217449 : Int) ∧ q11EdgeS005G028082P05LogArgument.den = (64913709257918715795069575470177587006250000 : Nat) := N3.canonical hInt2 (-8403719965182374399711248736940609794344951) (8899280843213290911130211076538327880932509) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68741620574499541398180622057081118966217449 := by decide +kernel
  have hInt6 : (68741620574499541398180622057081118966217449 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 68741620574499541398180622057081118966217449 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 64913709257918715795069575470177587006250000 := by decide +kernel
  have hInt9 : (64913709257918715795069575470177587006250000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 64913709257918715795069575470177587006250000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68741620574499541398180622057081118966217449 : Int) * 1 * (64913709257918715795069575470177587006250000 : Int) = (68741620574499541398180622057081118966217449 : Int) * 64913709257918715795069575470177587006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P05LogArgument / pow2z (0 : Int)) = N3.frac (68741620574499541398180622057081118966217449) (64913709257918715795069575470177587006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (64913709257918715795069575470177587006250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (68741620574499541398180622057081118966217449 : Int) * 3 ≤ (4 : Int) * 64913709257918715795069575470177587006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G028082P05LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (64913709257918715795069575470177587006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 64913709257918715795069575470177587006250000 ≤ (68741620574499541398180622057081118966217449 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G028082P05LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 145 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G028082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G028082P05LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68741620574499541398180622057081118966217449 : Int) - (Nat.log2 64913709257918715795069575470177587006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G028082P05LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G028082P05LogDown_exact : rdn (q11EdgeS005G028082P05LogArgument / pow2z q11EdgeS005G028082P05LogK) = q11EdgeS005G028082P05LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G028082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G028082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P05LogArgument = N3.frac (68741620574499541398180622057081118966217449) (64913709257918715795069575470177587006250000) := by simp only [q11EdgeS005G028082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68741620574499541398180622057081118966217449 : Int) * 1 * (64913709257918715795069575470177587006250000 : Int) = (68741620574499541398180622057081118966217449 : Int) * 64913709257918715795069575470177587006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P05LogArgument / pow2z q11EdgeS005G028082P05LogK) = N3.frac (68741620574499541398180622057081118966217449) (64913709257918715795069575470177587006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64913709257918715795069575470177587006250000 : Nat) := by decide +kernel
  have hInt17 : (1164348979558 : Int) * 64913709257918715795069575470177587006250000 ≤ (68741620574499541398180622057081118966217449 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (68741620574499541398180622057081118966217449 : Int) * 1099511627776 < ((1164348979558 : Int)+1) * 64913709257918715795069575470177587006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G028082P05LogArgument / pow2z q11EdgeS005G028082P05LogK)) = N3.frac (1164348979558) 1099511627776 := root129_rdn_cert (1164348979558 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082P05LogDown = N3.frac (582174489779) (549755813888) := by simp only [q11EdgeS005G028082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1164348979558 : Int) * 549755813888 = (582174489779 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G028082P05LogArgument / pow2z q11EdgeS005G028082P05LogK)) = q11EdgeS005G028082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082P05LogUp_exact : rup (q11EdgeS005G028082P05LogArgument / pow2z q11EdgeS005G028082P05LogK) = q11EdgeS005G028082P05LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082P05LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G028082P05LogK]
  have hBridge8 : pow2z q11EdgeS005G028082P05LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P05LogArgument = N3.frac (68741620574499541398180622057081118966217449) (64913709257918715795069575470177587006250000) := by simp only [q11EdgeS005G028082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68741620574499541398180622057081118966217449 : Int) * 1 * (64913709257918715795069575470177587006250000 : Int) = (68741620574499541398180622057081118966217449 : Int) * 64913709257918715795069575470177587006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P05LogArgument / pow2z q11EdgeS005G028082P05LogK) = N3.frac (68741620574499541398180622057081118966217449) (64913709257918715795069575470177587006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (64913709257918715795069575470177587006250000 : Nat) := by decide +kernel
  have hInt17 : ((1164348979559 : Int)-1) * 64913709257918715795069575470177587006250000 < (68741620574499541398180622057081118966217449 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (68741620574499541398180622057081118966217449 : Int) * 1099511627776 ≤ (1164348979559 : Int) * 64913709257918715795069575470177587006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G028082P05LogArgument / pow2z q11EdgeS005G028082P05LogK)) = N3.frac (1164348979559) 1099511627776 := root129_rup_cert (1164348979559 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082P05LogUp = N3.frac (1164348979559) (1099511627776) := by simp only [q11EdgeS005G028082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1164348979559 : Int) * 1099511627776 = (1164348979559 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G028082P05LogArgument / pow2z q11EdgeS005G028082P05LogK)) = q11EdgeS005G028082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082P05LogY_exact : logCoordinate q11EdgeS005G028082P05LogDown = q11EdgeS005G028082P05LogY := by
  have hBridge1 : q11EdgeS005G028082P05LogDown = N3.frac (582174489779) (549755813888) := by simp only [q11EdgeS005G028082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((582174489779 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (32418675891 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082P05LogDown - (1 : Rat)) = N3.frac (32418675891) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((582174489779 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1131930303667 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P05LogDown + (1 : Rat)) = N3.frac (1131930303667) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32418675891 : Int) * 549755813888 * (1131930303667 : Int) = (32418675891 : Int) * 549755813888 * (1131930303667 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G028082P05LogDown - (1 : Rat)) / (q11EdgeS005G028082P05LogDown + (1 : Rat))) = N3.frac (32418675891) (1131930303667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G028082P05LogDown = ((q11EdgeS005G028082P05LogDown - (1 : Rat)) / (q11EdgeS005G028082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G028082P05LogDown = N3.frac (32418675891) (1131930303667) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G028082P05LogY = N3.frac (32418675891) (1131930303667) := by simp only [q11EdgeS005G028082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32418675891 : Int) * 1131930303667 = (32418675891 : Int) * 1131930303667 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G028082P05LogDown = q11EdgeS005G028082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G028082P05LogH0 : Rat := ((189967079072201637140332545730239890292330416118073428360882129677633993634204540305351784137222642910765971663651335863604 : Rat) / 189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695)
def q11EdgeS005G028082P05LogH1 : Rat := ((148297557296534684193795762647350219103509091209803433078815494257714954404803404334488942972715767 : Rat) / 444673694940009988728524677312388181169702485649815020567774395870560514535863366049928762188541765)
def q11EdgeS005G028082P05LogH2 : Rat := ((23150765030999965994697684179690632660152265971100906204963947864622023584 : Rat) / 115686001511756802430354035753806127669007778179945804193188553776263135295)
def q11EdgeS005G028082P05LogH3 : Rat := ((18069602588604265303277528256317869670247608055335 : Rat) / 126406519233955488773393414454997649246832532130717)
def q11EdgeS005G028082P05LogH4 : Rat := ((14103387070875066511910708 : Rat) / 126845355023607016531042011)
def q11EdgeS005G028082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P05LogP1 : Rat := ((1050970546525704643881 : Rat) / 1281266212359666833646889)
def q11EdgeS005G028082P05LogP2 : Rat := ((1104539089664538309505065630650049030742161 : Rat) / 1641643106934486867186927460454514925283539378321)
def q11EdgeS005G028082P05LogP3 : Rat := ((1160838050723744112763195855362758649492276435631402969637366841 : Rat) / 2103381845668305498733709740978293230345595966908105530785246432295693369)
def q11EdgeS005G028082P05LogP4 : Rat := ((1220006600596966999414261629926681669950054608239559118799419568421682976858462949921 : Rat) / 2694992090545515083203179862499322310119409003938272851925905429518548572944626460908659164779041)
def q11EdgeS005G028082P05LogP5 : Rat := ((1282191003794361468817686163826678120388769483792489382764985243192115552914467733787302256095252042083401 : Rat) / 3453002308192512396154518479569504452186512980153899736958539249640157457196705348706891457422117889805936439691902053449)
def q11EdgeS005G028082P05LogP6 : Rat := ((1347544980008101909641822317774159144420163642135723224052650362988500531930141331889725371598777710616269262905338348006319281 : Rat) / 4424215188687007331346943356984501551792887777998178507456490151649953819431619119929561804078484095774505390776290354579576090034053384470570161)
theorem q11EdgeS005G028082P05LogH6_exact : hsum (q11EdgeS005G028082P05LogY ^ 2) 6 0 = q11EdgeS005G028082P05LogH6 := by
  have hBridge1 : q11EdgeS005G028082P05LogY = N3.frac (32418675891) (1131930303667) := by simp only [q11EdgeS005G028082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32418675891 : Int) * (32418675891 : Int) * (1281266212359666833646889 : Int) = (1050970546525704643881 : Int) * 1131930303667 * 1131930303667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) = N3.frac (1050970546525704643881) (1281266212359666833646889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P05LogY ^ 2) = (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) := pow_two q11EdgeS005G028082P05LogY
  have hBridge8 : (q11EdgeS005G028082P05LogY ^ 2) = N3.frac (1050970546525704643881) (1281266212359666833646889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G028082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G028082P05LogH5_exact : hsum (q11EdgeS005G028082P05LogY ^ 2) 5 1 = q11EdgeS005G028082P05LogH5 := by
  have hBridge1 : q11EdgeS005G028082P05LogY = N3.frac (32418675891) (1131930303667) := by simp only [q11EdgeS005G028082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32418675891 : Int) * (32418675891 : Int) * (1281266212359666833646889 : Int) = (1050970546525704643881 : Int) * 1131930303667 * 1131930303667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) = N3.frac (1050970546525704643881) (1281266212359666833646889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P05LogY ^ 2) = (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) := pow_two q11EdgeS005G028082P05LogY
  have hBridge8 : (q11EdgeS005G028082P05LogY ^ 2) = N3.frac (1050970546525704643881) (1281266212359666833646889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P05LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P05LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1050970546525704643881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1281266212359666833646889 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH6)) = q11EdgeS005G028082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P05LogY ^ 2) 5 0 q11EdgeS005G028082P05LogH6 q11EdgeS005G028082P05LogH5 q11EdgeS005G028082P05LogH6_exact hBridge32
theorem q11EdgeS005G028082P05LogH4_exact : hsum (q11EdgeS005G028082P05LogY ^ 2) 4 2 = q11EdgeS005G028082P05LogH4 := by
  have hBridge1 : q11EdgeS005G028082P05LogY = N3.frac (32418675891) (1131930303667) := by simp only [q11EdgeS005G028082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32418675891 : Int) * (32418675891 : Int) * (1281266212359666833646889 : Int) = (1050970546525704643881 : Int) * 1131930303667 * 1131930303667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) = N3.frac (1050970546525704643881) (1281266212359666833646889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P05LogY ^ 2) = (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) := pow_two q11EdgeS005G028082P05LogY
  have hBridge8 : (q11EdgeS005G028082P05LogY ^ 2) = N3.frac (1050970546525704643881) (1281266212359666833646889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P05LogH4 = N3.frac (14103387070875066511910708) (126845355023607016531042011) := by simp only [q11EdgeS005G028082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P05LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P05LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14093928335956335170115779 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1050970546525704643881 : Int) * (1 : Int) * (14093928335956335170115779 : Int) = (1050970546525704643881 : Int) * 1281266212359666833646889 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH5) = N3.frac (1050970546525704643881) (14093928335956335170115779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14093928335956335170115779 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (126845355023607016531042011 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14093928335956335170115779 + (1050970546525704643881 : Int) * 9) * (126845355023607016531042011 : Int) = (14103387070875066511910708 : Int) * 9 * 14093928335956335170115779 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH5)) = N3.frac (14103387070875066511910708) (126845355023607016531042011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126845355023607016531042011 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (126845355023607016531042011 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14103387070875066511910708 : Int) * 126845355023607016531042011 = (14103387070875066511910708 : Int) * 126845355023607016531042011 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH5)) = q11EdgeS005G028082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P05LogY ^ 2) 4 1 q11EdgeS005G028082P05LogH5 q11EdgeS005G028082P05LogH4 q11EdgeS005G028082P05LogH5_exact hBridge32
theorem q11EdgeS005G028082P05LogH3_exact : hsum (q11EdgeS005G028082P05LogY ^ 2) 3 3 = q11EdgeS005G028082P05LogH3 := by
  have hBridge1 : q11EdgeS005G028082P05LogY = N3.frac (32418675891) (1131930303667) := by simp only [q11EdgeS005G028082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32418675891 : Int) * (32418675891 : Int) * (1281266212359666833646889 : Int) = (1050970546525704643881 : Int) * 1131930303667 * 1131930303667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) = N3.frac (1050970546525704643881) (1281266212359666833646889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P05LogY ^ 2) = (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) := pow_two q11EdgeS005G028082P05LogY
  have hBridge8 : (q11EdgeS005G028082P05LogY ^ 2) = N3.frac (1050970546525704643881) (1281266212359666833646889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P05LogH3 = N3.frac (18069602588604265303277528256317869670247608055335) (126406519233955488773393414454997649246832532130717) := by simp only [q11EdgeS005G028082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P05LogH4 = N3.frac (14103387070875066511910708) (126845355023607016531042011) := by simp only [q11EdgeS005G028082P05LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (126845355023607016531042011 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18058074176279355539056202064999664178118933161531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1050970546525704643881 : Int) * (14103387070875066511910708 : Int) * (18058074176279355539056202064999664178118933161531 : Int) = (1646916046415680603046598759743641732667841972 : Int) * 1281266212359666833646889 * 126845355023607016531042011 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH4) = N3.frac (1646916046415680603046598759743641732667841972) (18058074176279355539056202064999664178118933161531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18058074176279355539056202064999664178118933161531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (126406519233955488773393414454997649246832532130717 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 18058074176279355539056202064999664178118933161531 + (1646916046415680603046598759743641732667841972 : Int) * 7) * (126406519233955488773393414454997649246832532130717 : Int) = (18069602588604265303277528256317869670247608055335 : Int) * 7 * 18058074176279355539056202064999664178118933161531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH4)) = N3.frac (18069602588604265303277528256317869670247608055335) (126406519233955488773393414454997649246832532130717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126406519233955488773393414454997649246832532130717 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (126406519233955488773393414454997649246832532130717 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18069602588604265303277528256317869670247608055335 : Int) * 126406519233955488773393414454997649246832532130717 = (18069602588604265303277528256317869670247608055335 : Int) * 126406519233955488773393414454997649246832532130717 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH4)) = q11EdgeS005G028082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P05LogY ^ 2) 3 2 q11EdgeS005G028082P05LogH4 q11EdgeS005G028082P05LogH3 q11EdgeS005G028082P05LogH4_exact hBridge32
theorem q11EdgeS005G028082P05LogH2_exact : hsum (q11EdgeS005G028082P05LogY ^ 2) 2 4 = q11EdgeS005G028082P05LogH2 := by
  have hBridge1 : q11EdgeS005G028082P05LogY = N3.frac (32418675891) (1131930303667) := by simp only [q11EdgeS005G028082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32418675891 : Int) * (32418675891 : Int) * (1281266212359666833646889 : Int) = (1050970546525704643881 : Int) * 1131930303667 * 1131930303667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) = N3.frac (1050970546525704643881) (1281266212359666833646889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P05LogY ^ 2) = (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) := pow_two q11EdgeS005G028082P05LogY
  have hBridge8 : (q11EdgeS005G028082P05LogY ^ 2) = N3.frac (1050970546525704643881) (1281266212359666833646889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P05LogH2 = N3.frac (23150765030999965994697684179690632660152265971100906204963947864622023584) (115686001511756802430354035753806127669007778179945804193188553776263135295) := by simp only [q11EdgeS005G028082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P05LogH3 = N3.frac (18069602588604265303277528256317869670247608055335) (126406519233955488773393414454997649246832532130717) := by simp only [q11EdgeS005G028082P05LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (126406519233955488773393414454997649246832532130717 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23137200302351360486070807150761225533801555635989160838637710755252627059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1050970546525704643881 : Int) * (18069602588604265303277528256317869670247608055335 : Int) * (23137200302351360486070807150761225533801555635989160838637710755252627059 : Int) = (2712945729721101725375405785881425270142067022349073265247421873879305 : Int) * 1281266212359666833646889 * 126406519233955488773393414454997649246832532130717 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH3) = N3.frac (2712945729721101725375405785881425270142067022349073265247421873879305) (23137200302351360486070807150761225533801555635989160838637710755252627059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23137200302351360486070807150761225533801555635989160838637710755252627059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (115686001511756802430354035753806127669007778179945804193188553776263135295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 23137200302351360486070807150761225533801555635989160838637710755252627059 + (2712945729721101725375405785881425270142067022349073265247421873879305 : Int) * 5) * (115686001511756802430354035753806127669007778179945804193188553776263135295 : Int) = (23150765030999965994697684179690632660152265971100906204963947864622023584 : Int) * 5 * 23137200302351360486070807150761225533801555635989160838637710755252627059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH3)) = N3.frac (23150765030999965994697684179690632660152265971100906204963947864622023584) (115686001511756802430354035753806127669007778179945804193188553776263135295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115686001511756802430354035753806127669007778179945804193188553776263135295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (115686001511756802430354035753806127669007778179945804193188553776263135295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (23150765030999965994697684179690632660152265971100906204963947864622023584 : Int) * 115686001511756802430354035753806127669007778179945804193188553776263135295 = (23150765030999965994697684179690632660152265971100906204963947864622023584 : Int) * 115686001511756802430354035753806127669007778179945804193188553776263135295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH3)) = q11EdgeS005G028082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P05LogY ^ 2) 2 3 q11EdgeS005G028082P05LogH3 q11EdgeS005G028082P05LogH2 q11EdgeS005G028082P05LogH3_exact hBridge32
theorem q11EdgeS005G028082P05LogH1_exact : hsum (q11EdgeS005G028082P05LogY ^ 2) 1 5 = q11EdgeS005G028082P05LogH1 := by
  have hBridge1 : q11EdgeS005G028082P05LogY = N3.frac (32418675891) (1131930303667) := by simp only [q11EdgeS005G028082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32418675891 : Int) * (32418675891 : Int) * (1281266212359666833646889 : Int) = (1050970546525704643881 : Int) * 1131930303667 * 1131930303667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) = N3.frac (1050970546525704643881) (1281266212359666833646889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P05LogY ^ 2) = (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) := pow_two q11EdgeS005G028082P05LogY
  have hBridge8 : (q11EdgeS005G028082P05LogY ^ 2) = N3.frac (1050970546525704643881) (1281266212359666833646889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P05LogH1 = N3.frac (148297557296534684193795762647350219103509091209803433078815494257714954404803404334488942972715767) (444673694940009988728524677312388181169702485649815020567774395870560514535863366049928762188541765) := by simp only [q11EdgeS005G028082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P05LogH2 = N3.frac (23150765030999965994697684179690632660152265971100906204963947864622023584) (115686001511756802430354035753806127669007778179945804193188553776263135295) := by simp only [q11EdgeS005G028082P05LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (115686001511756802430354035753806127669007778179945804193188553776263135295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (148224564980003329576174892437462727056567495216605006855924798623520171511954455349976254062847255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1050970546525704643881 : Int) * (23150765030999965994697684179690632660152265971100906204963947864622023584 : Int) * (148224564980003329576174892437462727056567495216605006855924798623520171511954455349976254062847255 : Int) = (24330772177118205873623403295830682313865331066142074296898544731594297616316328170896303289504 : Int) * 1281266212359666833646889 * 115686001511756802430354035753806127669007778179945804193188553776263135295 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH2) = N3.frac (24330772177118205873623403295830682313865331066142074296898544731594297616316328170896303289504) (148224564980003329576174892437462727056567495216605006855924798623520171511954455349976254062847255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (148224564980003329576174892437462727056567495216605006855924798623520171511954455349976254062847255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (444673694940009988728524677312388181169702485649815020567774395870560514535863366049928762188541765 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 148224564980003329576174892437462727056567495216605006855924798623520171511954455349976254062847255 + (24330772177118205873623403295830682313865331066142074296898544731594297616316328170896303289504 : Int) * 3) * (444673694940009988728524677312388181169702485649815020567774395870560514535863366049928762188541765 : Int) = (148297557296534684193795762647350219103509091209803433078815494257714954404803404334488942972715767 : Int) * 3 * 148224564980003329576174892437462727056567495216605006855924798623520171511954455349976254062847255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH2)) = N3.frac (148297557296534684193795762647350219103509091209803433078815494257714954404803404334488942972715767) (444673694940009988728524677312388181169702485649815020567774395870560514535863366049928762188541765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (444673694940009988728524677312388181169702485649815020567774395870560514535863366049928762188541765 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (444673694940009988728524677312388181169702485649815020567774395870560514535863366049928762188541765 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (148297557296534684193795762647350219103509091209803433078815494257714954404803404334488942972715767 : Int) * 444673694940009988728524677312388181169702485649815020567774395870560514535863366049928762188541765 = (148297557296534684193795762647350219103509091209803433078815494257714954404803404334488942972715767 : Int) * 444673694940009988728524677312388181169702485649815020567774395870560514535863366049928762188541765 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH2)) = q11EdgeS005G028082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P05LogY ^ 2) 1 4 q11EdgeS005G028082P05LogH2 q11EdgeS005G028082P05LogH1 q11EdgeS005G028082P05LogH2_exact hBridge32
theorem q11EdgeS005G028082P05LogH0_exact : hsum (q11EdgeS005G028082P05LogY ^ 2) 0 6 = q11EdgeS005G028082P05LogH0 := by
  have hBridge1 : q11EdgeS005G028082P05LogY = N3.frac (32418675891) (1131930303667) := by simp only [q11EdgeS005G028082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32418675891 : Int) * (32418675891 : Int) * (1281266212359666833646889 : Int) = (1050970546525704643881 : Int) * 1131930303667 * 1131930303667 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) = N3.frac (1050970546525704643881) (1281266212359666833646889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P05LogY ^ 2) = (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) := pow_two q11EdgeS005G028082P05LogY
  have hBridge8 : (q11EdgeS005G028082P05LogY ^ 2) = N3.frac (1050970546525704643881) (1281266212359666833646889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P05LogH0 = N3.frac (189967079072201637140332545730239890292330416118073428360882129677633993634204540305351784137222642910765971663651335863604) (189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695) := by simp only [q11EdgeS005G028082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P05LogH1 = N3.frac (148297557296534684193795762647350219103509091209803433078815494257714954404803404334488942972715767) (444673694940009988728524677312388181169702485649815020567774395870560514535863366049928762188541765) := by simp only [q11EdgeS005G028082P05LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (444673694940009988728524677312388181169702485649815020567774395870560514535863366049928762188541765 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1050970546525704643881 : Int) * (148297557296534684193795762647350219103509091209803433078815494257714954404803404334488942972715767 : Int) * (189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695 : Int) = (51952121613455351834029353917145422072202209608942828162470947425333488385746126472753979006158971439467480596722923909 : Int) * 1281266212359666833646889 * 444673694940009988728524677312388181169702485649815020567774395870560514535863366049928762188541765 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH1) = N3.frac (51952121613455351834029353917145422072202209608942828162470947425333488385746126472753979006158971439467480596722923909) (189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695 + (51952121613455351834029353917145422072202209608942828162470947425333488385746126472753979006158971439467480596722923909 : Int) * 1) * (189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695 : Int) = (189967079072201637140332545730239890292330416118073428360882129677633993634204540305351784137222642910765971663651335863604 : Int) * 1 * 189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH1)) = N3.frac (189967079072201637140332545730239890292330416118073428360882129677633993634204540305351784137222642910765971663651335863604) (189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (189967079072201637140332545730239890292330416118073428360882129677633993634204540305351784137222642910765971663651335863604 : Int) * 189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695 = (189967079072201637140332545730239890292330416118073428360882129677633993634204540305351784137222642910765971663651335863604 : Int) * 189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P05LogY ^ 2) * q11EdgeS005G028082P05LogH1)) = q11EdgeS005G028082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P05LogY ^ 2) 0 5 q11EdgeS005G028082P05LogH1 q11EdgeS005G028082P05LogH0 q11EdgeS005G028082P05LogH1_exact hBridge32
theorem q11EdgeS005G028082P05LogP0_exact : (q11EdgeS005G028082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P05LogP0 := by
  have hBridge1 : q11EdgeS005G028082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G028082P05LogP1_exact : (q11EdgeS005G028082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P05LogP1 := by
  have hBridge1 : q11EdgeS005G028082P05LogP1 = N3.frac (1050970546525704643881) (1281266212359666833646889) := by simp only [q11EdgeS005G028082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P05LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P05LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P05LogY = N3.frac (32418675891) (1131930303667) := by simp only [q11EdgeS005G028082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32418675891 : Int) * (32418675891 : Int) * (1281266212359666833646889 : Int) = (1050970546525704643881 : Int) * 1131930303667 * 1131930303667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) = N3.frac (1050970546525704643881) (1281266212359666833646889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P05LogY ^ 2) = (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) := pow_two q11EdgeS005G028082P05LogY
  have hBridge10 : (q11EdgeS005G028082P05LogY ^ 2) = N3.frac (1050970546525704643881) (1281266212359666833646889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1050970546525704643881 : Int) * (1281266212359666833646889 : Int) = (1050970546525704643881 : Int) * 1 * 1281266212359666833646889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P05LogP0 * (q11EdgeS005G028082P05LogY ^ 2)) = N3.frac (1050970546525704643881) (1281266212359666833646889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1050970546525704643881 : Int) * 1281266212359666833646889 = (1050970546525704643881 : Int) * 1281266212359666833646889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P05LogP0 * (q11EdgeS005G028082P05LogY ^ 2)) = q11EdgeS005G028082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P05LogY ^ 2) 0 q11EdgeS005G028082P05LogP0 q11EdgeS005G028082P05LogP1 q11EdgeS005G028082P05LogP0_exact hBridge19
theorem q11EdgeS005G028082P05LogP2_exact : (q11EdgeS005G028082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P05LogP2 := by
  have hBridge1 : q11EdgeS005G028082P05LogP2 = N3.frac (1104539089664538309505065630650049030742161) (1641643106934486867186927460454514925283539378321) := by simp only [q11EdgeS005G028082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P05LogP1 = N3.frac (1050970546525704643881) (1281266212359666833646889) := by simp only [q11EdgeS005G028082P05LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P05LogY = N3.frac (32418675891) (1131930303667) := by simp only [q11EdgeS005G028082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32418675891 : Int) * (32418675891 : Int) * (1281266212359666833646889 : Int) = (1050970546525704643881 : Int) * 1131930303667 * 1131930303667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) = N3.frac (1050970546525704643881) (1281266212359666833646889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P05LogY ^ 2) = (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) := pow_two q11EdgeS005G028082P05LogY
  have hBridge10 : (q11EdgeS005G028082P05LogY ^ 2) = N3.frac (1050970546525704643881) (1281266212359666833646889) := hBridge9.trans hBridge8
  have hInt11 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1641643106934486867186927460454514925283539378321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1050970546525704643881 : Int) * (1050970546525704643881 : Int) * (1641643106934486867186927460454514925283539378321 : Int) = (1104539089664538309505065630650049030742161 : Int) * 1281266212359666833646889 * 1281266212359666833646889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P05LogP1 * (q11EdgeS005G028082P05LogY ^ 2)) = N3.frac (1104539089664538309505065630650049030742161) (1641643106934486867186927460454514925283539378321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1641643106934486867186927460454514925283539378321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1641643106934486867186927460454514925283539378321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1104539089664538309505065630650049030742161 : Int) * 1641643106934486867186927460454514925283539378321 = (1104539089664538309505065630650049030742161 : Int) * 1641643106934486867186927460454514925283539378321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P05LogP1 * (q11EdgeS005G028082P05LogY ^ 2)) = q11EdgeS005G028082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P05LogY ^ 2) 1 q11EdgeS005G028082P05LogP1 q11EdgeS005G028082P05LogP2 q11EdgeS005G028082P05LogP1_exact hBridge19
theorem q11EdgeS005G028082P05LogP3_exact : (q11EdgeS005G028082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P05LogP3 := by
  have hBridge1 : q11EdgeS005G028082P05LogP3 = N3.frac (1160838050723744112763195855362758649492276435631402969637366841) (2103381845668305498733709740978293230345595966908105530785246432295693369) := by simp only [q11EdgeS005G028082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P05LogP2 = N3.frac (1104539089664538309505065630650049030742161) (1641643106934486867186927460454514925283539378321) := by simp only [q11EdgeS005G028082P05LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P05LogY = N3.frac (32418675891) (1131930303667) := by simp only [q11EdgeS005G028082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32418675891 : Int) * (32418675891 : Int) * (1281266212359666833646889 : Int) = (1050970546525704643881 : Int) * 1131930303667 * 1131930303667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) = N3.frac (1050970546525704643881) (1281266212359666833646889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P05LogY ^ 2) = (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) := pow_two q11EdgeS005G028082P05LogY
  have hBridge10 : (q11EdgeS005G028082P05LogY ^ 2) = N3.frac (1050970546525704643881) (1281266212359666833646889) := hBridge9.trans hBridge8
  have hInt11 : (1641643106934486867186927460454514925283539378321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2103381845668305498733709740978293230345595966908105530785246432295693369 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1104539089664538309505065630650049030742161 : Int) * (1050970546525704643881 : Int) * (2103381845668305498733709740978293230345595966908105530785246432295693369 : Int) = (1160838050723744112763195855362758649492276435631402969637366841 : Int) * 1641643106934486867186927460454514925283539378321 * 1281266212359666833646889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P05LogP2 * (q11EdgeS005G028082P05LogY ^ 2)) = N3.frac (1160838050723744112763195855362758649492276435631402969637366841) (2103381845668305498733709740978293230345595966908105530785246432295693369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2103381845668305498733709740978293230345595966908105530785246432295693369 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2103381845668305498733709740978293230345595966908105530785246432295693369 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1160838050723744112763195855362758649492276435631402969637366841 : Int) * 2103381845668305498733709740978293230345595966908105530785246432295693369 = (1160838050723744112763195855362758649492276435631402969637366841 : Int) * 2103381845668305498733709740978293230345595966908105530785246432295693369 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P05LogP2 * (q11EdgeS005G028082P05LogY ^ 2)) = q11EdgeS005G028082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P05LogY ^ 2) 2 q11EdgeS005G028082P05LogP2 q11EdgeS005G028082P05LogP3 q11EdgeS005G028082P05LogP2_exact hBridge19
theorem q11EdgeS005G028082P05LogP4_exact : (q11EdgeS005G028082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P05LogP4 := by
  have hBridge1 : q11EdgeS005G028082P05LogP4 = N3.frac (1220006600596966999414261629926681669950054608239559118799419568421682976858462949921) (2694992090545515083203179862499322310119409003938272851925905429518548572944626460908659164779041) := by simp only [q11EdgeS005G028082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P05LogP3 = N3.frac (1160838050723744112763195855362758649492276435631402969637366841) (2103381845668305498733709740978293230345595966908105530785246432295693369) := by simp only [q11EdgeS005G028082P05LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P05LogY = N3.frac (32418675891) (1131930303667) := by simp only [q11EdgeS005G028082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32418675891 : Int) * (32418675891 : Int) * (1281266212359666833646889 : Int) = (1050970546525704643881 : Int) * 1131930303667 * 1131930303667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) = N3.frac (1050970546525704643881) (1281266212359666833646889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P05LogY ^ 2) = (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) := pow_two q11EdgeS005G028082P05LogY
  have hBridge10 : (q11EdgeS005G028082P05LogY ^ 2) = N3.frac (1050970546525704643881) (1281266212359666833646889) := hBridge9.trans hBridge8
  have hInt11 : (2103381845668305498733709740978293230345595966908105530785246432295693369 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2694992090545515083203179862499322310119409003938272851925905429518548572944626460908659164779041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1160838050723744112763195855362758649492276435631402969637366841 : Int) * (1050970546525704643881 : Int) * (2694992090545515083203179862499322310119409003938272851925905429518548572944626460908659164779041 : Int) = (1220006600596966999414261629926681669950054608239559118799419568421682976858462949921 : Int) * 2103381845668305498733709740978293230345595966908105530785246432295693369 * 1281266212359666833646889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P05LogP3 * (q11EdgeS005G028082P05LogY ^ 2)) = N3.frac (1220006600596966999414261629926681669950054608239559118799419568421682976858462949921) (2694992090545515083203179862499322310119409003938272851925905429518548572944626460908659164779041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2694992090545515083203179862499322310119409003938272851925905429518548572944626460908659164779041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2694992090545515083203179862499322310119409003938272851925905429518548572944626460908659164779041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1220006600596966999414261629926681669950054608239559118799419568421682976858462949921 : Int) * 2694992090545515083203179862499322310119409003938272851925905429518548572944626460908659164779041 = (1220006600596966999414261629926681669950054608239559118799419568421682976858462949921 : Int) * 2694992090545515083203179862499322310119409003938272851925905429518548572944626460908659164779041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P05LogP3 * (q11EdgeS005G028082P05LogY ^ 2)) = q11EdgeS005G028082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P05LogY ^ 2) 3 q11EdgeS005G028082P05LogP3 q11EdgeS005G028082P05LogP4 q11EdgeS005G028082P05LogP3_exact hBridge19
theorem q11EdgeS005G028082P05LogP5_exact : (q11EdgeS005G028082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P05LogP5 := by
  have hBridge1 : q11EdgeS005G028082P05LogP5 = N3.frac (1282191003794361468817686163826678120388769483792489382764985243192115552914467733787302256095252042083401) (3453002308192512396154518479569504452186512980153899736958539249640157457196705348706891457422117889805936439691902053449) := by simp only [q11EdgeS005G028082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P05LogP4 = N3.frac (1220006600596966999414261629926681669950054608239559118799419568421682976858462949921) (2694992090545515083203179862499322310119409003938272851925905429518548572944626460908659164779041) := by simp only [q11EdgeS005G028082P05LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P05LogY = N3.frac (32418675891) (1131930303667) := by simp only [q11EdgeS005G028082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32418675891 : Int) * (32418675891 : Int) * (1281266212359666833646889 : Int) = (1050970546525704643881 : Int) * 1131930303667 * 1131930303667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) = N3.frac (1050970546525704643881) (1281266212359666833646889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P05LogY ^ 2) = (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) := pow_two q11EdgeS005G028082P05LogY
  have hBridge10 : (q11EdgeS005G028082P05LogY ^ 2) = N3.frac (1050970546525704643881) (1281266212359666833646889) := hBridge9.trans hBridge8
  have hInt11 : (2694992090545515083203179862499322310119409003938272851925905429518548572944626460908659164779041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3453002308192512396154518479569504452186512980153899736958539249640157457196705348706891457422117889805936439691902053449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1220006600596966999414261629926681669950054608239559118799419568421682976858462949921 : Int) * (1050970546525704643881 : Int) * (3453002308192512396154518479569504452186512980153899736958539249640157457196705348706891457422117889805936439691902053449 : Int) = (1282191003794361468817686163826678120388769483792489382764985243192115552914467733787302256095252042083401 : Int) * 2694992090545515083203179862499322310119409003938272851925905429518548572944626460908659164779041 * 1281266212359666833646889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P05LogP4 * (q11EdgeS005G028082P05LogY ^ 2)) = N3.frac (1282191003794361468817686163826678120388769483792489382764985243192115552914467733787302256095252042083401) (3453002308192512396154518479569504452186512980153899736958539249640157457196705348706891457422117889805936439691902053449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3453002308192512396154518479569504452186512980153899736958539249640157457196705348706891457422117889805936439691902053449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3453002308192512396154518479569504452186512980153899736958539249640157457196705348706891457422117889805936439691902053449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1282191003794361468817686163826678120388769483792489382764985243192115552914467733787302256095252042083401 : Int) * 3453002308192512396154518479569504452186512980153899736958539249640157457196705348706891457422117889805936439691902053449 = (1282191003794361468817686163826678120388769483792489382764985243192115552914467733787302256095252042083401 : Int) * 3453002308192512396154518479569504452186512980153899736958539249640157457196705348706891457422117889805936439691902053449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P05LogP4 * (q11EdgeS005G028082P05LogY ^ 2)) = q11EdgeS005G028082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P05LogY ^ 2) 4 q11EdgeS005G028082P05LogP4 q11EdgeS005G028082P05LogP5 q11EdgeS005G028082P05LogP4_exact hBridge19
theorem q11EdgeS005G028082P05LogP6_exact : (q11EdgeS005G028082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P05LogP6 := by
  have hBridge1 : q11EdgeS005G028082P05LogP6 = N3.frac (1347544980008101909641822317774159144420163642135723224052650362988500531930141331889725371598777710616269262905338348006319281) (4424215188687007331346943356984501551792887777998178507456490151649953819431619119929561804078484095774505390776290354579576090034053384470570161) := by simp only [q11EdgeS005G028082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P05LogP5 = N3.frac (1282191003794361468817686163826678120388769483792489382764985243192115552914467733787302256095252042083401) (3453002308192512396154518479569504452186512980153899736958539249640157457196705348706891457422117889805936439691902053449) := by simp only [q11EdgeS005G028082P05LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P05LogY = N3.frac (32418675891) (1131930303667) := by simp only [q11EdgeS005G028082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (32418675891 : Int) * (32418675891 : Int) * (1281266212359666833646889 : Int) = (1050970546525704643881 : Int) * 1131930303667 * 1131930303667 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) = N3.frac (1050970546525704643881) (1281266212359666833646889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P05LogY ^ 2) = (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) := pow_two q11EdgeS005G028082P05LogY
  have hBridge10 : (q11EdgeS005G028082P05LogY ^ 2) = N3.frac (1050970546525704643881) (1281266212359666833646889) := hBridge9.trans hBridge8
  have hInt11 : (3453002308192512396154518479569504452186512980153899736958539249640157457196705348706891457422117889805936439691902053449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4424215188687007331346943356984501551792887777998178507456490151649953819431619119929561804078484095774505390776290354579576090034053384470570161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1282191003794361468817686163826678120388769483792489382764985243192115552914467733787302256095252042083401 : Int) * (1050970546525704643881 : Int) * (4424215188687007331346943356984501551792887777998178507456490151649953819431619119929561804078484095774505390776290354579576090034053384470570161 : Int) = (1347544980008101909641822317774159144420163642135723224052650362988500531930141331889725371598777710616269262905338348006319281 : Int) * 3453002308192512396154518479569504452186512980153899736958539249640157457196705348706891457422117889805936439691902053449 * 1281266212359666833646889 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P05LogP5 * (q11EdgeS005G028082P05LogY ^ 2)) = N3.frac (1347544980008101909641822317774159144420163642135723224052650362988500531930141331889725371598777710616269262905338348006319281) (4424215188687007331346943356984501551792887777998178507456490151649953819431619119929561804078484095774505390776290354579576090034053384470570161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4424215188687007331346943356984501551792887777998178507456490151649953819431619119929561804078484095774505390776290354579576090034053384470570161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4424215188687007331346943356984501551792887777998178507456490151649953819431619119929561804078484095774505390776290354579576090034053384470570161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1347544980008101909641822317774159144420163642135723224052650362988500531930141331889725371598777710616269262905338348006319281 : Int) * 4424215188687007331346943356984501551792887777998178507456490151649953819431619119929561804078484095774505390776290354579576090034053384470570161 = (1347544980008101909641822317774159144420163642135723224052650362988500531930141331889725371598777710616269262905338348006319281 : Int) * 4424215188687007331346943356984501551792887777998178507456490151649953819431619119929561804078484095774505390776290354579576090034053384470570161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P05LogP5 * (q11EdgeS005G028082P05LogY ^ 2)) = q11EdgeS005G028082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P05LogY ^ 2) 5 q11EdgeS005G028082P05LogP5 q11EdgeS005G028082P05LogP6 q11EdgeS005G028082P05LogP5_exact hBridge19
def q11EdgeS005G028082P05LogPositive : QI := ⟨((62997627595 : Rat) / 1099511627776), ((62997627597 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P05LogPositive_exact : logPos q11EdgeS005G028082P05LogArgument q11EdgeS005G028082P05LogK = q11EdgeS005G028082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G028082P05LogArgument q11EdgeS005G028082P05LogK q11EdgeS005G028082P05LogDown q11EdgeS005G028082P05LogUp q11EdgeS005G028082P05LogY q11EdgeS005G028082P05LogH0 q11EdgeS005G028082P05LogP6 q11EdgeS005G028082P05LogPositive
    q11EdgeS005G028082P05LogDown_exact q11EdgeS005G028082P05LogUp_exact q11EdgeS005G028082P05LogY_exact q11EdgeS005G028082P05LogH0_exact q11EdgeS005G028082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P05LogDown = N3.frac (582174489779) (549755813888) := by simp only [q11EdgeS005G028082P05LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P05LogUp = N3.frac (1164348979559) (1099511627776) := by simp only [q11EdgeS005G028082P05LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P05LogY = N3.frac (32418675891) (1131930303667) := by simp only [q11EdgeS005G028082P05LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G028082P05LogH0 = N3.frac (189967079072201637140332545730239890292330416118073428360882129677633993634204540305351784137222642910765971663651335863604) (189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695) := by simp only [q11EdgeS005G028082P05LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P05LogP6 = N3.frac (1347544980008101909641822317774159144420163642135723224052650362988500531930141331889725371598777710616269262905338348006319281) (4424215188687007331346943356984501551792887777998178507456490151649953819431619119929561804078484095774505390776290354579576090034053384470570161) := by simp only [q11EdgeS005G028082P05LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (582174489779 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G028082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1131930303667 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1131930303667 ≤ (32418675891 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G028082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (214970687320136136316116524809829977049790346586109248050736291570865696305129868195254312524648435720566878283386553780474108908361565 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32418675891 : Int) * (189967079072201637140332545730239890292330416118073428360882129677633993634204540305351784137222642910765971663651335863604 : Int) * (214970687320136136316116524809829977049790346586109248050736291570865696305129868195254312524648435720566878283386553780474108908361565 : Int) = (6158481166401673862252028883987582921066457003212984861370645144873048751351234203759845662683215929430550869915602722991362659171164 : Int) * 1131930303667 * 189915126950588181788498516376322744870258213908464485532719658730208660145818794178879030158216483939326504183054612939695 := by decide +kernel
  have hBridge21 : (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogH0) = N3.frac (6158481166401673862252028883987582921066457003212984861370645144873048751351234203759845662683215929430550869915602722991362659171164) (214970687320136136316116524809829977049790346586109248050736291570865696305129868195254312524648435720566878283386553780474108908361565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (214970687320136136316116524809829977049790346586109248050736291570865696305129868195254312524648435720566878283386553780474108908361565 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (214970687320136136316116524809829977049790346586109248050736291570865696305129868195254312524648435720566878283386553780474108908361565 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (6158481166401673862252028883987582921066457003212984861370645144873048751351234203759845662683215929430550869915602722991362659171164 : Int) * (214970687320136136316116524809829977049790346586109248050736291570865696305129868195254312524648435720566878283386553780474108908361565 : Int) = (12316962332803347724504057767975165842132914006425969722741290289746097502702468407519691325366431858861101739831205445982725318342328 : Int) * 1 * 214970687320136136316116524809829977049790346586109248050736291570865696305129868195254312524648435720566878283386553780474108908361565 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogH0)) = N3.frac (12316962332803347724504057767975165842132914006425969722741290289746097502702468407519691325366431858861101739831205445982725318342328) (214970687320136136316116524809829977049790346586109248050736291570865696305129868195254312524648435720566878283386553780474108908361565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4424215188687007331346943356984501551792887777998178507456490151649953819431619119929561804078484095774505390776290354579576090034053384470570161 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5007903242018637911589000882203715226933556190840331079318097721147127107915759115763352184540802861631065798538134841923022667708378579854661584365359080387 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32418675891 : Int) * (1347544980008101909641822317774159144420163642135723224052650362988500531930141331889725371598777710616269262905338348006319281 : Int) * (5007903242018637911589000882203715226933556190840331079318097721147127107915759115763352184540802861631065798538134841923022667708378579854661584365359080387 : Int) = (43685623955426730362776405618530873838011146239580122233444447637267700904724348492356069374860311092223823105713632917710230790603154371 : Int) * 1131930303667 * 4424215188687007331346943356984501551792887777998178507456490151649953819431619119929561804078484095774505390776290354579576090034053384470570161 := by decide +kernel
  have hBridge31 : (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogP6) = N3.frac (43685623955426730362776405618530873838011146239580122233444447637267700904724348492356069374860311092223823105713632917710230790603154371) (5007903242018637911589000882203715226933556190840331079318097721147127107915759115763352184540802861631065798538134841923022667708378579854661584365359080387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1131930303667 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (32418675891 : Int) * (32418675891 : Int) * (1281266212359666833646889 : Int) = (1050970546525704643881 : Int) * 1131930303667 * 1131930303667 := by decide +kernel
  have hBridge36 : (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) = N3.frac (1050970546525704643881) (1281266212359666833646889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G028082P05LogY ^ 2) = (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogY) := pow_two q11EdgeS005G028082P05LogY
  have hBridge38 : (q11EdgeS005G028082P05LogY ^ 2) = N3.frac (1050970546525704643881) (1281266212359666833646889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1281266212359666833646889 - (1050970546525704643881 : Int) * 1) * (1281266212359666833646889 : Int) = (1280215241813141129003008 : Int) * 1 * 1281266212359666833646889 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G028082P05LogY ^ 2)) = N3.frac (1280215241813141129003008) (1281266212359666833646889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5007903242018637911589000882203715226933556190840331079318097721147127107915759115763352184540802861631065798538134841923022667708378579854661584365359080387 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1281266212359666833646889 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5003795462732458823578074238886233174823315525402690153689056014194361272749966805706460514462331460876751437457512830295183852449612903243598393161877028864 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1280215241813141129003008 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (43685623955426730362776405618530873838011146239580122233444447637267700904724348492356069374860311092223823105713632917710230790603154371 : Int) * 1281266212359666833646889 * (5003795462732458823578074238886233174823315525402690153689056014194361272749966805706460514462331460876751437457512830295183852449612903243598393161877028864 : Int) = (43685623955426730362776405618530873838011146239580122233444447637267700904724348492356069374860311092223823105713632917710230790603154371 : Int) * 5007903242018637911589000882203715226933556190840331079318097721147127107915759115763352184540802861631065798538134841923022667708378579854661584365359080387 * (1280215241813141129003008 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogP6) / ((1 : Rat) - (q11EdgeS005G028082P05LogY ^ 2))) = N3.frac (43685623955426730362776405618530873838011146239580122233444447637267700904724348492356069374860311092223823105713632917710230790603154371) (5003795462732458823578074238886233174823315525402690153689056014194361272749966805706460514462331460876751437457512830295183852449612903243598393161877028864) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5003795462732458823578074238886233174823315525402690153689056014194361272749966805706460514462331460876751437457512830295183852449612903243598393161877028864 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2501897731366229411789037119443116587411657762701345076844528007097180636374983402853230257231165730438375718728756415147591926224806451621799196580938514432 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (43685623955426730362776405618530873838011146239580122233444447637267700904724348492356069374860311092223823105713632917710230790603154371 : Int) * (2501897731366229411789037119443116587411657762701345076844528007097180636374983402853230257231165730438375718728756415147591926224806451621799196580938514432 : Int) = (43685623955426730362776405618530873838011146239580122233444447637267700904724348492356069374860311092223823105713632917710230790603154371 : Int) * 1 * 5003795462732458823578074238886233174823315525402690153689056014194361272749966805706460514462331460876751437457512830295183852449612903243598393161877028864 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogP6) / ((1 : Rat) - (q11EdgeS005G028082P05LogY ^ 2)))) = N3.frac (43685623955426730362776405618530873838011146239580122233444447637267700904724348492356069374860311092223823105713632917710230790603154371) (2501897731366229411789037119443116587411657762701345076844528007097180636374983402853230257231165730438375718728756415147591926224806451621799196580938514432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G028082P05LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G028082P05LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G028082P05LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G028082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1164348979559 : Int) * 549755813888 - (582174489779 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G028082P05LogUp - q11EdgeS005G028082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1164348979558 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (582174489779 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1164348979558 : Int) = (1 : Int) * 1099511627776 * (582174489779 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G028082P05LogUp - q11EdgeS005G028082P05LogDown) / q11EdgeS005G028082P05LogDown) = N3.frac (1) (1164348979558) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (214970687320136136316116524809829977049790346586109248050736291570865696305129868195254312524648435720566878283386553780474108908361565 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2501897731366229411789037119443116587411657762701345076844528007097180636374983402853230257231165730438375718728756415147591926224806451621799196580938514432 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((12316962332803347724504057767975165842132914006425969722741290289746097502702468407519691325366431858861101739831205445982725318342328 : Int) * 2501897731366229411789037119443116587411657762701345076844528007097180636374983402853230257231165730438375718728756415147591926224806451621799196580938514432 - (43685623955426730362776405618530873838011146239580122233444447637267700904724348492356069374860311092223823105713632917710230790603154371 : Int) * 214970687320136136316116524809829977049790346586109248050736291570865696305129868195254312524648435720566878283386553780474108908361565) * (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 : Int) = (7884181455646594332555291306094595824591803221665382508587490061592722837799867075705691358047720280176280845035739454573165746720339792954101824599769370907 : Int) * 214970687320136136316116524809829977049790346586109248050736291570865696305129868195254312524648435720566878283386553780474108908361565 * 2501897731366229411789037119443116587411657762701345076844528007097180636374983402853230257231165730438375718728756415147591926224806451621799196580938514432 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogP6) / ((1 : Rat) - (q11EdgeS005G028082P05LogY ^ 2))))) = N3.frac (7884181455646594332555291306094595824591803221665382508587490061592722837799867075705691358047720280176280845035739454573165746720339792954101824599769370907) (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G028082P05LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((7884181455646594332555291306094595824591803221665382508587490061592722837799867075705691358047720280176280845035739454573165746720339792954101824599769370907 : Int) * 1 + (0 : Int) * 137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760) * (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 : Int) = (7884181455646594332555291306094595824591803221665382508587490061592722837799867075705691358047720280176280845035739454573165746720339792954101824599769370907 : Int) * 137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogP6) / ((1 : Rat) - (q11EdgeS005G028082P05LogY ^ 2))))) + ((q11EdgeS005G028082P05LogK : Rat) * L2.lo)) = N3.frac (7884181455646594332555291306094595824591803221665382508587490061592722837799867075705691358047720280176280845035739454573165746720339792954101824599769370907) (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (214970687320136136316116524809829977049790346586109248050736291570865696305129868195254312524648435720566878283386553780474108908361565 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2501897731366229411789037119443116587411657762701345076844528007097180636374983402853230257231165730438375718728756415147591926224806451621799196580938514432 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((12316962332803347724504057767975165842132914006425969722741290289746097502702468407519691325366431858861101739831205445982725318342328 : Int) * 2501897731366229411789037119443116587411657762701345076844528007097180636374983402853230257231165730438375718728756415147591926224806451621799196580938514432 + (43685623955426730362776405618530873838011146239580122233444447637267700904724348492356069374860311092223823105713632917710230790603154371 : Int) * 214970687320136136316116524809829977049790346586109248050736291570865696305129868195254312524648435720566878283386553780474108908361565) * (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 : Int) = (7884181455646594337360709941191536164497207839703778630768716147946536283478756315805138457567398614335448476270373674717786288348839413902227211566116351717 : Int) * 214970687320136136316116524809829977049790346586109248050736291570865696305129868195254312524648435720566878283386553780474108908361565 * 2501897731366229411789037119443116587411657762701345076844528007097180636374983402853230257231165730438375718728756415147591926224806451621799196580938514432 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogP6) / ((1 : Rat) - (q11EdgeS005G028082P05LogY ^ 2))))) = N3.frac (7884181455646594337360709941191536164497207839703778630768716147946536283478756315805138457567398614335448476270373674717786288348839413902227211566116351717) (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1164348979558 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((7884181455646594337360709941191536164497207839703778630768716147946536283478756315805138457567398614335448476270373674717786288348839413902227211566116351717 : Int) * 1164348979558 + (1 : Int) * 137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760) * (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 : Int) = (7884181455764775722530454144422962518645482063159686483855928239883952490968956460706104962646618814616578489110999970629204895531339440927655074941268766437 : Int) * 137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 * 1164348979558 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogP6) / ((1 : Rat) - (q11EdgeS005G028082P05LogY ^ 2))))) + ((q11EdgeS005G028082P05LogUp - q11EdgeS005G028082P05LogDown) / q11EdgeS005G028082P05LogDown)) = N3.frac (7884181455764775722530454144422962518645482063159686483855928239883952490968956460706104962646618814616578489110999970629204895531339440927655074941268766437) (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G028082P05LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((7884181455764775722530454144422962518645482063159686483855928239883952490968956460706104962646618814616578489110999970629204895531339440927655074941268766437 : Int) * 1 + (0 : Int) * 137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760) * (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 : Int) = (7884181455764775722530454144422962518645482063159686483855928239883952490968956460706104962646618814616578489110999970629204895531339440927655074941268766437 : Int) * 137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogP6) / ((1 : Rat) - (q11EdgeS005G028082P05LogY ^ 2))))) + ((q11EdgeS005G028082P05LogUp - q11EdgeS005G028082P05LogDown) / q11EdgeS005G028082P05LogDown)) + ((q11EdgeS005G028082P05LogK : Rat) * L2.hi)) = N3.frac (7884181455764775722530454144422962518645482063159686483855928239883952490968956460706104962646618814616578489110999970629204895531339440927655074941268766437) (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 : Nat) := by decide +kernel
  have hInt113 : (62997627595 : Int) * 137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 ≤ (7884181455646594332555291306094595824591803221665382508587490061592722837799867075705691358047720280176280845035739454573165746720339792954101824599769370907 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (7884181455646594332555291306094595824591803221665382508587490061592722837799867075705691358047720280176280845035739454573165746720339792954101824599769370907 : Int) * 1099511627776 < ((62997627595 : Int)+1) * 137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogP6) / ((1 : Rat) - (q11EdgeS005G028082P05LogY ^ 2))))) + ((q11EdgeS005G028082P05LogK : Rat) * L2.lo))) = N3.frac (62997627595) 1099511627776 := root129_rdn_cert (62997627595 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 : Nat) := by decide +kernel
  have hInt117 : ((62997627597 : Int)-1) * 137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 < (7884181455764775722530454144422962518645482063159686483855928239883952490968956460706104962646618814616578489110999970629204895531339440927655074941268766437 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (7884181455764775722530454144422962518645482063159686483855928239883952490968956460706104962646618814616578489110999970629204895531339440927655074941268766437 : Int) * 1099511627776 ≤ (62997627597 : Int) * 137604375225142617648397041569371412307641176948573979226449040390344935000624087156927664147714115174110664530081602833117555942364354839198955811951618293760 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogP6) / ((1 : Rat) - (q11EdgeS005G028082P05LogY ^ 2))))) + ((q11EdgeS005G028082P05LogUp - q11EdgeS005G028082P05LogDown) / q11EdgeS005G028082P05LogDown)) + ((q11EdgeS005G028082P05LogK : Rat) * L2.hi))) = N3.frac (62997627597) 1099511627776 := root129_rup_cert (62997627597 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G028082P05LogPositive.lo = N3.frac (62997627595) (1099511627776) := by simp only [q11EdgeS005G028082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G028082P05LogPositive.hi = N3.frac (62997627597) (1099511627776) := by simp only [q11EdgeS005G028082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (62997627595 : Int) * 1099511627776 = (62997627595 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogP6) / ((1 : Rat) - (q11EdgeS005G028082P05LogY ^ 2))))) + ((q11EdgeS005G028082P05LogK : Rat) * L2.lo))) = q11EdgeS005G028082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (62997627597 : Int) * 1099511627776 = (62997627597 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082P05LogY * q11EdgeS005G028082P05LogP6) / ((1 : Rat) - (q11EdgeS005G028082P05LogY ^ 2))))) + ((q11EdgeS005G028082P05LogUp - q11EdgeS005G028082P05LogDown) / q11EdgeS005G028082P05LogDown)) + ((q11EdgeS005G028082P05LogK : Rat) * L2.hi))) = q11EdgeS005G028082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G028082P05LogValue : QI := ⟨((62997627595 : Rat) / 1099511627776), ((62997627597 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P05LogValue_exact : logI q11EdgeS005G028082P05LogArgument = q11EdgeS005G028082P05LogValue := by
  refine q11LogI082_exact q11EdgeS005G028082P05LogArgument q11EdgeS005G028082P05LogK q11EdgeS005G028082P05LogPositive q11EdgeS005G028082P05LogValue q11EdgeS005G028082P05LogK_exact q11EdgeS005G028082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P05LogArgument = N3.frac (68741620574499541398180622057081118966217449) (64913709257918715795069575470177587006250000) := by simp only [q11EdgeS005G028082P05LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64913709257918715795069575470177587006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 64913709257918715795069575470177587006250000 < (68741620574499541398180622057081118966217449 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G028082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P05LogPositive.lo = N3.frac (62997627595) (1099511627776) := by simp only [q11EdgeS005G028082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G028082P05LogPositive.hi = N3.frac (62997627597) (1099511627776) := by simp only [q11EdgeS005G028082P05LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G028082P05LogValue.lo = N3.frac (62997627595) (1099511627776) := by simp only [q11EdgeS005G028082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G028082P05LogValue.hi = N3.frac (62997627597) (1099511627776) := by simp only [q11EdgeS005G028082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (62997627595 : Int) * 1099511627776 = (62997627595 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082P05LogPositive.lo = q11EdgeS005G028082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (62997627597 : Int) * 1099511627776 = (62997627597 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G028082P05LogPositive.hi = q11EdgeS005G028082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G028082P05AtanMagnitude : Rat := ((6662063438417381314643 : Rat) / 4935436284362500000000)
def q11EdgeS005G028082P05AtanReduced : Rat := ((4935436284362500000000 : Rat) / 6662063438417381314643)
def q11EdgeS005G028082P05AtanRatio : Rat := ((-244445177802143943929 : Rat) / 41454562606757025258572)
def q11EdgeS005G028082P05AtanDown : Rat := ((-6483491767 : Rat) / 1099511627776)
def q11EdgeS005G028082P05AtanUp : Rat := ((-3241745883 : Rat) / 549755813888)
def q11EdgeS005G028082P05AtanIndex : Nat := 3
theorem q11EdgeS005G028082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G028082P05AtanArgument = q11EdgeS005G028082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS005G028082P05AtanArgument = N3.frac (-6662063438417381314643) (4935436284362500000000) := by simp only [q11EdgeS005G028082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (4935436284362500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-6662063438417381314643 : Int) * 1 < (0 : Int) * 4935436284362500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082P05AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G028082P05AtanArgument) = N3.frac (6662063438417381314643) (4935436284362500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-6662063438417381314643) (4935436284362500000000))
  have hBridge8 : q11EdgeS005G028082P05AtanMagnitude = N3.frac (6662063438417381314643) (4935436284362500000000) := by simp only [q11EdgeS005G028082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (4935436284362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4935436284362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6662063438417381314643 : Int) * 4935436284362500000000 = (6662063438417381314643 : Int) * 4935436284362500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G028082P05AtanArgument) = q11EdgeS005G028082P05AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G028082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082P05AtanMagnitude = q11EdgeS005G028082P05AtanReduced := by
  have hBridge1 : q11EdgeS005G028082P05AtanMagnitude = N3.frac (6662063438417381314643) (4935436284362500000000) := by simp only [q11EdgeS005G028082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4935436284362500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4935436284362500000000 < (6662063438417381314643 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G028082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4935436284362500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6662063438417381314643 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6662063438417381314643 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4935436284362500000000 * (6662063438417381314643 : Int) = (4935436284362500000000 : Int) * 1 * (6662063438417381314643 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G028082P05AtanMagnitude) = N3.frac (4935436284362500000000) (6662063438417381314643) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G028082P05AtanReduced = N3.frac (4935436284362500000000) (6662063438417381314643) := by simp only [q11EdgeS005G028082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (6662063438417381314643 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (6662063438417381314643 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4935436284362500000000 : Int) * 6662063438417381314643 = (4935436284362500000000 : Int) * 6662063438417381314643 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G028082P05AtanMagnitude) = q11EdgeS005G028082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G028082P05AtanIndex_exact : atIdx q11EdgeS005G028082P05AtanReduced = q11EdgeS005G028082P05AtanIndex := by
  have hBridge1 : q11EdgeS005G028082P05AtanReduced = N3.frac (4935436284362500000000) (6662063438417381314643) := by simp only [q11EdgeS005G028082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (6662063438417381314643 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 6662063438417381314643 ≤ (4935436284362500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (6662063438417381314643 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 6662063438417381314643 ≤ (4935436284362500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (6662063438417381314643 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 6662063438417381314643 ≤ (4935436284362500000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G028082P05AtanIndex]
theorem q11EdgeS005G028082P05AtanRatio_exact : (q11EdgeS005G028082P05AtanReduced - (q11EdgeS005G028082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082P05AtanReduced * ((q11EdgeS005G028082P05AtanIndex : Rat) / 4)) = q11EdgeS005G028082P05AtanRatio := by
  have hBridge1 : q11EdgeS005G028082P05AtanReduced = N3.frac (4935436284362500000000) (6662063438417381314643) := by simp only [q11EdgeS005G028082P05AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G028082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G028082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G028082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G028082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6662063438417381314643 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26648253753669525258572 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4935436284362500000000 : Int) * 4 - (3 : Int) * 6662063438417381314643) * (26648253753669525258572 : Int) = (-244445177802143943929 : Int) * 6662063438417381314643 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082P05AtanReduced - ((q11EdgeS005G028082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-244445177802143943929) (26648253753669525258572) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6662063438417381314643 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6662063438417381314643 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4935436284362500000000 : Int) * (3 : Int) * (6662063438417381314643 : Int) = (3701577213271875000000 : Int) * 6662063438417381314643 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P05AtanReduced * ((q11EdgeS005G028082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (3701577213271875000000) (6662063438417381314643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6662063438417381314643 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6662063438417381314643 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 6662063438417381314643 + (3701577213271875000000 : Int) * 1) * (6662063438417381314643 : Int) = (10363640651689256314643 : Int) * 1 * 6662063438417381314643 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G028082P05AtanReduced * ((q11EdgeS005G028082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (10363640651689256314643) (6662063438417381314643) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (26648253753669525258572 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6662063438417381314643 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (41454562606757025258572 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10363640651689256314643 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-244445177802143943929 : Int) * 6662063438417381314643 * (41454562606757025258572 : Int) = (-244445177802143943929 : Int) * 26648253753669525258572 * (10363640651689256314643 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G028082P05AtanReduced - ((q11EdgeS005G028082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P05AtanReduced * ((q11EdgeS005G028082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-244445177802143943929) (41454562606757025258572) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G028082P05AtanRatio = N3.frac (-244445177802143943929) (41454562606757025258572) := by simp only [q11EdgeS005G028082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (41454562606757025258572 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (41454562606757025258572 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-244445177802143943929 : Int) * 41454562606757025258572 = (-244445177802143943929 : Int) * 41454562606757025258572 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082P05AtanReduced - ((q11EdgeS005G028082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P05AtanReduced * ((q11EdgeS005G028082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082P05AtanDown_exact : rdn q11EdgeS005G028082P05AtanRatio = q11EdgeS005G028082P05AtanDown := by
  have hBridge1 : q11EdgeS005G028082P05AtanRatio = N3.frac (-244445177802143943929) (41454562606757025258572) := by simp only [q11EdgeS005G028082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (41454562606757025258572 : Nat) := by decide +kernel
  have hInt3 : (-6483491767 : Int) * 41454562606757025258572 ≤ (-244445177802143943929 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-244445177802143943929 : Int) * 1099511627776 < ((-6483491767 : Int)+1) * 41454562606757025258572 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G028082P05AtanRatio) = N3.frac (-6483491767) 1099511627776 := root129_rdn_cert (-6483491767 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P05AtanDown = N3.frac (-6483491767) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-6483491767 : Int) * 1099511627776 = (-6483491767 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G028082P05AtanRatio) = q11EdgeS005G028082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G028082P05AtanUp_exact : rup q11EdgeS005G028082P05AtanRatio = q11EdgeS005G028082P05AtanUp := by
  have hBridge1 : q11EdgeS005G028082P05AtanRatio = N3.frac (-244445177802143943929) (41454562606757025258572) := by simp only [q11EdgeS005G028082P05AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (41454562606757025258572 : Nat) := by decide +kernel
  have hInt3 : ((-6483491766 : Int)-1) * 41454562606757025258572 < (-244445177802143943929 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-244445177802143943929 : Int) * 1099511627776 ≤ (-6483491766 : Int) * 41454562606757025258572 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G028082P05AtanRatio) = N3.frac (-6483491766) 1099511627776 := root129_rup_cert (-6483491766 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P05AtanUp = N3.frac (-3241745883) (549755813888) := by simp only [q11EdgeS005G028082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-6483491766 : Int) * 549755813888 = (-3241745883 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G028082P05AtanRatio) = q11EdgeS005G028082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G028082P05AtanH0 : Rat := ((8947392125014437715536581664752176776439405798955000465116130214969670503079242598831711438273776365127510401239752801033493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G028082P05AtanH1 : Rat := ((2467013558246549884564924480329537771920693806192417483407663986269746330782521986152736647896515323 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G028082P05AtanH2 : Rat := ((1224394606292819558742166672130572357704369431771151503224388717825144461813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G028082P05AtanH3 : Rat := ((144684749220975577269453260065819718923617068565919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G028082P05AtanH4 : Rat := ((13297805694771486110727335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G028082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P05AtanP1 : Rat := ((42035665492756782289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G028082P05AtanP2 : Rat := ((1766997173418943296365920861808944079521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G028082P05AtanP3 : Rat := ((74276902108485446547710186439330138311871228970504900403569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G028082P05AtanP4 : Rat := ((3122279010870535169827280158286199509234085575281428032244744098954077971589441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G028082P05AtanP5 : Rat := ((131247076076009333574624219638364387382970698748741340441995213744205511930445331068493906128210449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G028082P05AtanP6 : Rat := ((5517058186833529775070107797767791267288821743139361227870404141505085162395199215193544004681280932805384139067937761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G028082P05AtanH6_exact : hsum (-q11EdgeS005G028082P05AtanDown ^ 2) 6 0 = q11EdgeS005G028082P05AtanH6 := by
  have hBridge1 : q11EdgeS005G028082P05AtanDown = N3.frac (-6483491767) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6483491767 : Int) * (-6483491767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42035665492756782289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P05AtanDown ^ 2) = (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) := pow_two q11EdgeS005G028082P05AtanDown
  have hBridge8 : (q11EdgeS005G028082P05AtanDown ^ 2) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P05AtanDown ^ 2)) = N3.frac (-42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G028082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G028082P05AtanH5_exact : hsum (-q11EdgeS005G028082P05AtanDown ^ 2) 5 1 = q11EdgeS005G028082P05AtanH5 := by
  have hBridge1 : q11EdgeS005G028082P05AtanDown = N3.frac (-6483491767) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6483491767 : Int) * (-6483491767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42035665492756782289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P05AtanDown ^ 2) = (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) := pow_two q11EdgeS005G028082P05AtanDown
  have hBridge8 : (q11EdgeS005G028082P05AtanDown ^ 2) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P05AtanDown ^ 2)) = N3.frac (-42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P05AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P05AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-42035665492756782289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH6)) = q11EdgeS005G028082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P05AtanDown ^ 2) 5 0 q11EdgeS005G028082P05AtanH6 q11EdgeS005G028082P05AtanH5 q11EdgeS005G028082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_17184b1e6d112426 : q11EdgeS005G028082P05AtanH4 = N3.frac (13297805694771486110727335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P05AtanH4_exact : hsum (-q11EdgeS005G028082P05AtanDown ^ 2) 4 2 = q11EdgeS005G028082P05AtanH4 := by
  have hBridge1 : q11EdgeS005G028082P05AtanDown = N3.frac (-6483491767) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6483491767 : Int) * (-6483491767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42035665492756782289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P05AtanDown ^ 2) = (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) := pow_two q11EdgeS005G028082P05AtanDown
  have hBridge8 : (q11EdgeS005G028082P05AtanDown ^ 2) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P05AtanDown ^ 2)) = N3.frac (-42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P05AtanH4 = N3.frac (13297805694771486110727335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17184b1e6d112426
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P05AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P05AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-42035665492756782289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-42035665492756782289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH5) = N3.frac (-42035665492756782289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-42035665492756782289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297805694771486110727335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH5)) = N3.frac (13297805694771486110727335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297805694771486110727335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297805694771486110727335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH5)) = q11EdgeS005G028082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P05AtanDown ^ 2) 4 1 q11EdgeS005G028082P05AtanH5 q11EdgeS005G028082P05AtanH4 q11EdgeS005G028082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0ec7cffa8d7cfa13 : q11EdgeS005G028082P05AtanH3 = N3.frac (144684749220975577269453260065819718923617068565919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P05AtanH3_exact : hsum (-q11EdgeS005G028082P05AtanDown ^ 2) 3 3 = q11EdgeS005G028082P05AtanH3 := by
  have hBridge1 : q11EdgeS005G028082P05AtanDown = N3.frac (-6483491767) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6483491767 : Int) * (-6483491767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42035665492756782289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P05AtanDown ^ 2) = (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) := pow_two q11EdgeS005G028082P05AtanDown
  have hBridge8 : (q11EdgeS005G028082P05AtanDown ^ 2) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P05AtanDown ^ 2)) = N3.frac (-42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P05AtanH3 = N3.frac (144684749220975577269453260065819718923617068565919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0ec7cffa8d7cfa13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P05AtanH4 = N3.frac (13297805694771486110727335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17184b1e6d112426
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-42035665492756782289 : Int) * (13297805694771486110727335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-558982111973090387362624727471431760036169815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH4) = N3.frac (-558982111973090387362624727471431760036169815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-558982111973090387362624727471431760036169815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144684749220975577269453260065819718923617068565919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH4)) = N3.frac (144684749220975577269453260065819718923617068565919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144684749220975577269453260065819718923617068565919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144684749220975577269453260065819718923617068565919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH4)) = q11EdgeS005G028082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P05AtanDown ^ 2) 3 2 q11EdgeS005G028082P05AtanH4 q11EdgeS005G028082P05AtanH3 q11EdgeS005G028082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a31fa31566715b48 : q11EdgeS005G028082P05AtanH2 = N3.frac (1224394606292819558742166672130572357704369431771151503224388717825144461813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P05AtanH2_exact : hsum (-q11EdgeS005G028082P05AtanDown ^ 2) 2 4 = q11EdgeS005G028082P05AtanH2 := by
  have hBridge1 : q11EdgeS005G028082P05AtanDown = N3.frac (-6483491767) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6483491767 : Int) * (-6483491767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42035665492756782289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P05AtanDown ^ 2) = (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) := pow_two q11EdgeS005G028082P05AtanDown
  have hBridge8 : (q11EdgeS005G028082P05AtanDown ^ 2) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P05AtanDown ^ 2)) = N3.frac (-42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P05AtanH2 = N3.frac (1224394606292819558742166672130572357704369431771151503224388717825144461813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a31fa31566715b48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P05AtanH3 = N3.frac (144684749220975577269453260065819718923617068565919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0ec7cffa8d7cfa13
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-42035665492756782289 : Int) * (144684749220975577269453260065819718923617068565919 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-6081919720156331811699176854034752815381752730486950776875934128208591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH3) = N3.frac (-6081919720156331811699176854034752815381752730486950776875934128208591) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-6081919720156331811699176854034752815381752730486950776875934128208591 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224394606292819558742166672130572357704369431771151503224388717825144461813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH3)) = N3.frac (1224394606292819558742166672130572357704369431771151503224388717825144461813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224394606292819558742166672130572357704369431771151503224388717825144461813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224394606292819558742166672130572357704369431771151503224388717825144461813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH3)) = q11EdgeS005G028082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P05AtanDown ^ 2) 2 3 q11EdgeS005G028082P05AtanH3 q11EdgeS005G028082P05AtanH2 q11EdgeS005G028082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ce0820b699003c6b : q11EdgeS005G028082P05AtanH1 = N3.frac (2467013558246549884564924480329537771920693806192417483407663986269746330782521986152736647896515323) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P05AtanH1_exact : hsum (-q11EdgeS005G028082P05AtanDown ^ 2) 1 5 = q11EdgeS005G028082P05AtanH1 := by
  have hBridge1 : q11EdgeS005G028082P05AtanDown = N3.frac (-6483491767) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6483491767 : Int) * (-6483491767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42035665492756782289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P05AtanDown ^ 2) = (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) := pow_two q11EdgeS005G028082P05AtanDown
  have hBridge8 : (q11EdgeS005G028082P05AtanDown ^ 2) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P05AtanDown ^ 2)) = N3.frac (-42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P05AtanH1 = N3.frac (2467013558246549884564924480329537771920693806192417483407663986269746330782521986152736647896515323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ce0820b699003c6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P05AtanH2 = N3.frac (1224394606292819558742166672130572357704369431771151503224388717825144461813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a31fa31566715b48
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-42035665492756782289 : Int) * (1224394606292819558742166672130572357704369431771151503224388717825144461813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-51468242101260601325590296294920445429917129516465881169070764917452494117849123784562515229957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH2) = N3.frac (-51468242101260601325590296294920445429917129516465881169070764917452494117849123784562515229957) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-51468242101260601325590296294920445429917129516465881169070764917452494117849123784562515229957 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467013558246549884564924480329537771920693806192417483407663986269746330782521986152736647896515323 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH2)) = N3.frac (2467013558246549884564924480329537771920693806192417483407663986269746330782521986152736647896515323) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467013558246549884564924480329537771920693806192417483407663986269746330782521986152736647896515323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467013558246549884564924480329537771920693806192417483407663986269746330782521986152736647896515323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH2)) = q11EdgeS005G028082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P05AtanDown ^ 2) 1 4 q11EdgeS005G028082P05AtanH2 q11EdgeS005G028082P05AtanH1 q11EdgeS005G028082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e6690143984ce91b : q11EdgeS005G028082P05AtanH0 = N3.frac (8947392125014437715536581664752176776439405798955000465116130214969670503079242598831711438273776365127510401239752801033493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P05AtanH0_exact : hsum (-q11EdgeS005G028082P05AtanDown ^ 2) 0 6 = q11EdgeS005G028082P05AtanH0 := by
  have hBridge1 : q11EdgeS005G028082P05AtanDown = N3.frac (-6483491767) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-6483491767 : Int) * (-6483491767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42035665492756782289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P05AtanDown ^ 2) = (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) := pow_two q11EdgeS005G028082P05AtanDown
  have hBridge8 : (q11EdgeS005G028082P05AtanDown ^ 2) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P05AtanDown ^ 2)) = N3.frac (-42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P05AtanH0 = N3.frac (8947392125014437715536581664752176776439405798955000465116130214969670503079242598831711438273776365127510401239752801033493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6690143984ce91b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P05AtanH1 = N3.frac (2467013558246549884564924480329537771920693806192417483407663986269746330782521986152736647896515323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ce0820b699003c6b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-42035665492756782289 : Int) * (2467013558246549884564924480329537771920693806192417483407663986269746330782521986152736647896515323 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-103702556700547621178266238259368113024773198259006842104455443673507209112140560009710841901220797894089645817263514347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH1) = N3.frac (-103702556700547621178266238259368113024773198259006842104455443673507209112140560009710841901220797894089645817263514347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-103702556700547621178266238259368113024773198259006842104455443673507209112140560009710841901220797894089645817263514347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947392125014437715536581664752176776439405798955000465116130214969670503079242598831711438273776365127510401239752801033493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH1)) = N3.frac (8947392125014437715536581664752176776439405798955000465116130214969670503079242598831711438273776365127510401239752801033493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947392125014437715536581664752176776439405798955000465116130214969670503079242598831711438273776365127510401239752801033493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947392125014437715536581664752176776439405798955000465116130214969670503079242598831711438273776365127510401239752801033493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P05AtanDown ^ 2)) * q11EdgeS005G028082P05AtanH1)) = q11EdgeS005G028082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P05AtanDown ^ 2) 0 5 q11EdgeS005G028082P05AtanH1 q11EdgeS005G028082P05AtanH0 q11EdgeS005G028082P05AtanH1_exact hBridge33
theorem q11EdgeS005G028082P05AtanP0_exact : (q11EdgeS005G028082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P05AtanP0 := by
  have hBridge1 : q11EdgeS005G028082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9a536ef1906e9fcb : q11EdgeS005G028082P05AtanP1 = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P05AtanP1_exact : (q11EdgeS005G028082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P05AtanP1 := by
  have hBridge1 : q11EdgeS005G028082P05AtanP1 = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9a536ef1906e9fcb
  have hBridge2 : q11EdgeS005G028082P05AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P05AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P05AtanDown = N3.frac (-6483491767) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6483491767 : Int) * (-6483491767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42035665492756782289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P05AtanDown ^ 2) = (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) := pow_two q11EdgeS005G028082P05AtanDown
  have hBridge10 : (q11EdgeS005G028082P05AtanDown ^ 2) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (42035665492756782289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42035665492756782289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P05AtanP0 * (q11EdgeS005G028082P05AtanDown ^ 2)) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42035665492756782289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (42035665492756782289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P05AtanP0 * (q11EdgeS005G028082P05AtanDown ^ 2)) = q11EdgeS005G028082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P05AtanDown ^ 2) 0 q11EdgeS005G028082P05AtanP0 q11EdgeS005G028082P05AtanP1 q11EdgeS005G028082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aa3f21b55c9c904c : q11EdgeS005G028082P05AtanP2 = N3.frac (1766997173418943296365920861808944079521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P05AtanP2_exact : (q11EdgeS005G028082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P05AtanP2 := by
  have hBridge1 : q11EdgeS005G028082P05AtanP2 = N3.frac (1766997173418943296365920861808944079521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa3f21b55c9c904c
  have hBridge2 : q11EdgeS005G028082P05AtanP1 = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9a536ef1906e9fcb
  have hBridge3 : q11EdgeS005G028082P05AtanDown = N3.frac (-6483491767) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6483491767 : Int) * (-6483491767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42035665492756782289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P05AtanDown ^ 2) = (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) := pow_two q11EdgeS005G028082P05AtanDown
  have hBridge10 : (q11EdgeS005G028082P05AtanDown ^ 2) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42035665492756782289 : Int) * (42035665492756782289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1766997173418943296365920861808944079521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P05AtanP1 * (q11EdgeS005G028082P05AtanDown ^ 2)) = N3.frac (1766997173418943296365920861808944079521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1766997173418943296365920861808944079521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1766997173418943296365920861808944079521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P05AtanP1 * (q11EdgeS005G028082P05AtanDown ^ 2)) = q11EdgeS005G028082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P05AtanDown ^ 2) 1 q11EdgeS005G028082P05AtanP1 q11EdgeS005G028082P05AtanP2 q11EdgeS005G028082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0b3e316bb11c5132 : q11EdgeS005G028082P05AtanP3 = N3.frac (74276902108485446547710186439330138311871228970504900403569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P05AtanP3_exact : (q11EdgeS005G028082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P05AtanP3 := by
  have hBridge1 : q11EdgeS005G028082P05AtanP3 = N3.frac (74276902108485446547710186439330138311871228970504900403569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b3e316bb11c5132
  have hBridge2 : q11EdgeS005G028082P05AtanP2 = N3.frac (1766997173418943296365920861808944079521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa3f21b55c9c904c
  have hBridge3 : q11EdgeS005G028082P05AtanDown = N3.frac (-6483491767) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6483491767 : Int) * (-6483491767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42035665492756782289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P05AtanDown ^ 2) = (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) := pow_two q11EdgeS005G028082P05AtanDown
  have hBridge10 : (q11EdgeS005G028082P05AtanDown ^ 2) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1766997173418943296365920861808944079521 : Int) * (42035665492756782289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (74276902108485446547710186439330138311871228970504900403569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P05AtanP2 * (q11EdgeS005G028082P05AtanDown ^ 2)) = N3.frac (74276902108485446547710186439330138311871228970504900403569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74276902108485446547710186439330138311871228970504900403569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (74276902108485446547710186439330138311871228970504900403569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P05AtanP2 * (q11EdgeS005G028082P05AtanDown ^ 2)) = q11EdgeS005G028082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P05AtanDown ^ 2) 2 q11EdgeS005G028082P05AtanP2 q11EdgeS005G028082P05AtanP3 q11EdgeS005G028082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ff45241dd1a96554 : q11EdgeS005G028082P05AtanP4 = N3.frac (3122279010870535169827280158286199509234085575281428032244744098954077971589441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P05AtanP4_exact : (q11EdgeS005G028082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P05AtanP4 := by
  have hBridge1 : q11EdgeS005G028082P05AtanP4 = N3.frac (3122279010870535169827280158286199509234085575281428032244744098954077971589441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff45241dd1a96554
  have hBridge2 : q11EdgeS005G028082P05AtanP3 = N3.frac (74276902108485446547710186439330138311871228970504900403569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b3e316bb11c5132
  have hBridge3 : q11EdgeS005G028082P05AtanDown = N3.frac (-6483491767) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6483491767 : Int) * (-6483491767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42035665492756782289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P05AtanDown ^ 2) = (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) := pow_two q11EdgeS005G028082P05AtanDown
  have hBridge10 : (q11EdgeS005G028082P05AtanDown ^ 2) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74276902108485446547710186439330138311871228970504900403569 : Int) * (42035665492756782289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3122279010870535169827280158286199509234085575281428032244744098954077971589441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P05AtanP3 * (q11EdgeS005G028082P05AtanDown ^ 2)) = N3.frac (3122279010870535169827280158286199509234085575281428032244744098954077971589441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3122279010870535169827280158286199509234085575281428032244744098954077971589441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3122279010870535169827280158286199509234085575281428032244744098954077971589441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P05AtanP3 * (q11EdgeS005G028082P05AtanDown ^ 2)) = q11EdgeS005G028082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P05AtanDown ^ 2) 3 q11EdgeS005G028082P05AtanP3 q11EdgeS005G028082P05AtanP4 q11EdgeS005G028082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4cf6c95c2313ee83 : q11EdgeS005G028082P05AtanP5 = N3.frac (131247076076009333574624219638364387382970698748741340441995213744205511930445331068493906128210449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P05AtanP5_exact : (q11EdgeS005G028082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P05AtanP5 := by
  have hBridge1 : q11EdgeS005G028082P05AtanP5 = N3.frac (131247076076009333574624219638364387382970698748741340441995213744205511930445331068493906128210449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4cf6c95c2313ee83
  have hBridge2 : q11EdgeS005G028082P05AtanP4 = N3.frac (3122279010870535169827280158286199509234085575281428032244744098954077971589441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff45241dd1a96554
  have hBridge3 : q11EdgeS005G028082P05AtanDown = N3.frac (-6483491767) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6483491767 : Int) * (-6483491767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42035665492756782289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P05AtanDown ^ 2) = (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) := pow_two q11EdgeS005G028082P05AtanDown
  have hBridge10 : (q11EdgeS005G028082P05AtanDown ^ 2) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3122279010870535169827280158286199509234085575281428032244744098954077971589441 : Int) * (42035665492756782289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (131247076076009333574624219638364387382970698748741340441995213744205511930445331068493906128210449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P05AtanP4 * (q11EdgeS005G028082P05AtanDown ^ 2)) = N3.frac (131247076076009333574624219638364387382970698748741340441995213744205511930445331068493906128210449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131247076076009333574624219638364387382970698748741340441995213744205511930445331068493906128210449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (131247076076009333574624219638364387382970698748741340441995213744205511930445331068493906128210449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P05AtanP4 * (q11EdgeS005G028082P05AtanDown ^ 2)) = q11EdgeS005G028082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P05AtanDown ^ 2) 4 q11EdgeS005G028082P05AtanP4 q11EdgeS005G028082P05AtanP5 q11EdgeS005G028082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aae5f25fbf2b3e4e : q11EdgeS005G028082P05AtanP6 = N3.frac (5517058186833529775070107797767791267288821743139361227870404141505085162395199215193544004681280932805384139067937761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P05AtanP6_exact : (q11EdgeS005G028082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P05AtanP6 := by
  have hBridge1 : q11EdgeS005G028082P05AtanP6 = N3.frac (5517058186833529775070107797767791267288821743139361227870404141505085162395199215193544004681280932805384139067937761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aae5f25fbf2b3e4e
  have hBridge2 : q11EdgeS005G028082P05AtanP5 = N3.frac (131247076076009333574624219638364387382970698748741340441995213744205511930445331068493906128210449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4cf6c95c2313ee83
  have hBridge3 : q11EdgeS005G028082P05AtanDown = N3.frac (-6483491767) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-6483491767 : Int) * (-6483491767 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (42035665492756782289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P05AtanDown ^ 2) = (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanDown) := pow_two q11EdgeS005G028082P05AtanDown
  have hBridge10 : (q11EdgeS005G028082P05AtanDown ^ 2) = N3.frac (42035665492756782289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (131247076076009333574624219638364387382970698748741340441995213744205511930445331068493906128210449 : Int) * (42035665492756782289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5517058186833529775070107797767791267288821743139361227870404141505085162395199215193544004681280932805384139067937761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P05AtanP5 * (q11EdgeS005G028082P05AtanDown ^ 2)) = N3.frac (5517058186833529775070107797767791267288821743139361227870404141505085162395199215193544004681280932805384139067937761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5517058186833529775070107797767791267288821743139361227870404141505085162395199215193544004681280932805384139067937761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5517058186833529775070107797767791267288821743139361227870404141505085162395199215193544004681280932805384139067937761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P05AtanP5 * (q11EdgeS005G028082P05AtanDown ^ 2)) = q11EdgeS005G028082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P05AtanDown ^ 2) 5 q11EdgeS005G028082P05AtanP5 q11EdgeS005G028082P05AtanP6 q11EdgeS005G028082P05AtanP5_exact hBridge19
def q11EdgeS005G028082P05AtanSeries : QI := ⟨((-911692621753907103297317583890847397555042334026965540854275967515760134838253476665595705538184872823609471945742905157183648597016463512210908167130210119183 : Rat) / (45045 * 2 ^ 520)), ((-911692621613287939848333713580378627105510850777740245638346610706765314365300370516519504152597990522684170568465328254110057167766536674826219692622807290353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G028082P05AtanShifted : QI := ⟨((9401470339029355452221692041185555858031508878656303200956437454105297967461612517396540922720137011644496919143008161337508314407468312330553993216924121759024878515039544609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9401470339042765940694019872035275900046127880425992376939092045985759890732414052946523241382175871081948820663172192091363995598203609959197579227783708564282551640515107551 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G028082P05AtanPositive : QI := ⟨((13759902639417730989278948755830122556883304933505934180948690280686857263452287599662082706317711480404728005334680902318865219861528485447906192750831235579202368091630904609 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13759902639431141477825001526646183454165296000222422958837144193049324113444226565050010198409274622504538357509255109452151746395526754775854874422245526149503632979738188511 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G028082P05AtanValue : QI := ⟨((-1026055291197 : Rat) / 1099511627776), ((-1026055291195 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_14b96ecfd8d0be9c : q11EdgeS005G028082P05AtanSeries.lo = N3.frac (-911692621753907103297317583890847397555042334026965540854275967515760134838253476665595705538184872823609471945742905157183648597016463512210908167130210119183) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_060a812951d7071d : q11EdgeS005G028082P05AtanSeries.hi = N3.frac (-911692621613287939848333713580378627105510850777740245638346610706765314365300370516519504152597990522684170568465328254110057167766536674826219692622807290353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P05AtanSeries_exact : atser q11EdgeS005G028082P05AtanRatio = q11EdgeS005G028082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G028082P05AtanRatio q11EdgeS005G028082P05AtanDown q11EdgeS005G028082P05AtanUp q11EdgeS005G028082P05AtanH0 q11EdgeS005G028082P05AtanP6 q11EdgeS005G028082P05AtanSeries
    q11EdgeS005G028082P05AtanDown_exact q11EdgeS005G028082P05AtanUp_exact q11EdgeS005G028082P05AtanH0_exact q11EdgeS005G028082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P05AtanDown = N3.frac (-6483491767) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P05AtanUp = N3.frac (-3241745883) (549755813888) := by simp only [q11EdgeS005G028082P05AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P05AtanH0 = N3.frac (8947392125014437715536581664752176776439405798955000465116130214969670503079242598831711438273776365127510401239752801033493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6690143984ce91b
  have hBridge7 : q11EdgeS005G028082P05AtanP6 = N3.frac (5517058186833529775070107797767791267288821743139361227870404141505085162395199215193544004681280932805384139067937761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aae5f25fbf2b3e4e
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-6483491767 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-6483491767 : Int) * (8947392125014437715536581664752176776439405798955000465116130214969670503079242598831711438273776365127510401239752801033493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-58010343178651741684815715210743892225373487071896802719061600947655798861417017538121084928567757755303399591644803878615840956752131 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanH0) = N3.frac (-58010343178651741684815715210743892225373487071896802719061600947655798861417017538121084928567757755303399591644803878615840956752131) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G028082P05AtanDown) = N3.frac (6483491767) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-6483491767) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (6483491767 : Int) * (5517058186833529775070107797767791267288821743139361227870404141505085162395199215193544004681280932805384139067937761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (35769801332395138096216405754629975659241572182774637254536776194410922639023132112032203865903294386857788278919357527111913687 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G028082P05AtanDown) * q11EdgeS005G028082P05AtanP6) = N3.frac (35769801332395138096216405754629975659241572182774637254536776194410922639023132112032203865903294386857788278919357527111913687) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (35769801332395138096216405754629975659241572182774637254536776194410922639023132112032203865903294386857788278919357527111913687 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (35769801332395138096216405754629975659241572182774637254536776194410922639023132112032203865903294386857788278919357527111913687 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G028082P05AtanDown) * q11EdgeS005G028082P05AtanP6) / (13 : Rat)) = N3.frac (35769801332395138096216405754629975659241572182774637254536776194410922639023132112032203865903294386857788278919357527111913687) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-58010343178651741684815715210743892225373487071896802719061600947655798861417017538121084928567757755303399591644803878615840956752131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (35769801332395138096216405754629975659241572182774637254536776194410922639023132112032203865903294386857788278919357527111913687 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-911692621753907103297317583890847397555042334026965540854275967515760134838253476665595705538184872823609471945742905157183648597016463512210908167130210119183 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanH0) - (((-q11EdgeS005G028082P05AtanDown) * q11EdgeS005G028082P05AtanP6) / (13 : Rat))) = N3.frac (-911692621753907103297317583890847397555042334026965540854275967515760134838253476665595705538184872823609471945742905157183648597016463512210908167130210119183) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-58010343178651741684815715210743892225373487071896802719061600947655798861417017538121084928567757755303399591644803878615840956752131 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (35769801332395138096216405754629975659241572182774637254536776194410922639023132112032203865903294386857788278919357527111913687 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-911692621753907103297317583642962674321544027020185848974690236197216039611625240491655846510917178935179166409359732366473818496091990739299760504244648268273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanH0) + (((-q11EdgeS005G028082P05AtanDown) * q11EdgeS005G028082P05AtanP6) / (13 : Rat))) = N3.frac (-911692621753907103297317583642962674321544027020185848974690236197216039611625240491655846510917178935179166409359732366473818496091990739299760504244648268273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-3241745883 : Int) * 1099511627776 - (-6483491767 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G028082P05AtanUp - q11EdgeS005G028082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-911692621753907103297317583642962674321544027020185848974690236197216039611625240491655846510917178935179166409359732366473818496091990739299760504244648268273 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-911692621613287939848333713580378627105510850777740245638346610706765314365300370516519504152597990522684170568465328254110057167766536674826219692622807290353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanH0) + (((-q11EdgeS005G028082P05AtanDown) * q11EdgeS005G028082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P05AtanUp - q11EdgeS005G028082P05AtanDown)) = N3.frac (-911692621613287939848333713580378627105510850777740245638346610706765314365300370516519504152597990522684170568465328254110057167766536674826219692622807290353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G028082P05AtanSeries.lo = N3.frac (-911692621753907103297317583890847397555042334026965540854275967515760134838253476665595705538184872823609471945742905157183648597016463512210908167130210119183) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14b96ecfd8d0be9c
  have hBridge53 : q11EdgeS005G028082P05AtanSeries.hi = N3.frac (-911692621613287939848333713580378627105510850777740245638346610706765314365300370516519504152597990522684170568465328254110057167766536674826219692622807290353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_060a812951d7071d
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-911692621753907103297317583890847397555042334026965540854275967515760134838253476665595705538184872823609471945742905157183648597016463512210908167130210119183 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-911692621753907103297317583890847397555042334026965540854275967515760134838253476665595705538184872823609471945742905157183648597016463512210908167130210119183 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanH0) - (((-q11EdgeS005G028082P05AtanDown) * q11EdgeS005G028082P05AtanP6) / (13 : Rat))) = q11EdgeS005G028082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-911692621613287939848333713580378627105510850777740245638346610706765314365300370516519504152597990522684170568465328254110057167766536674826219692622807290353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-911692621613287939848333713580378627105510850777740245638346610706765314365300370516519504152597990522684170568465328254110057167766536674826219692622807290353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G028082P05AtanDown * q11EdgeS005G028082P05AtanH0) + (((-q11EdgeS005G028082P05AtanDown) * q11EdgeS005G028082P05AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P05AtanUp - q11EdgeS005G028082P05AtanDown)) = q11EdgeS005G028082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_149a4c272f0e80d8 : q11EdgeS005G028082P05AtanShifted.lo = N3.frac (9401470339029355452221692041185555858031508878656303200956437454105297967461612517396540922720137011644496919143008161337508314407468312330553993216924121759024878515039544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7559aae3f9414e33 : q11EdgeS005G028082P05AtanShifted.hi = N3.frac (9401470339042765940694019872035275900046127880425992376939092045985759890732414052946523241382175871081948820663172192091363995598203609959197579227783708564282551640515107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P05AtanShifted_exact : atanS q11EdgeS005G028082P05AtanReduced = q11EdgeS005G028082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G028082P05AtanReduced q11EdgeS005G028082P05AtanRatio q11EdgeS005G028082P05AtanIndex q11EdgeS005G028082P05AtanSeries q11EdgeS005G028082P05AtanShifted
    q11EdgeS005G028082P05AtanIndex_exact q11EdgeS005G028082P05AtanRatio_exact q11EdgeS005G028082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P05AtanSeries.lo = N3.frac (-911692621753907103297317583890847397555042334026965540854275967515760134838253476665595705538184872823609471945742905157183648597016463512210908167130210119183) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14b96ecfd8d0be9c
  have hBridge9 : q11EdgeS005G028082P05AtanSeries.hi = N3.frac (-911692621613287939848333713580378627105510850777740245638346610706765314365300370516519504152597990522684170568465328254110057167766536674826219692622807290353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_060a812951d7071d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-911692621753907103297317583890847397555042334026965540854275967515760134838253476665595705538184872823609471945742905157183648597016463512210908167130210119183 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9401470339029355452221692041185555858031508878656303200956437454105297967461612517396540922720137011644496919143008161337508314407468312330553993216924121759024878515039544609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G028082P05AtanSeries.lo) = N3.frac (9401470339029355452221692041185555858031508878656303200956437454105297967461612517396540922720137011644496919143008161337508314407468312330553993216924121759024878515039544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-911692621613287939848333713580378627105510850777740245638346610706765314365300370516519504152597990522684170568465328254110057167766536674826219692622807290353 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9401470339042765940694019872035275900046127880425992376939092045985759890732414052946523241382175871081948820663172192091363995598203609959197579227783708564282551640515107551 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G028082P05AtanSeries.hi) = N3.frac (9401470339042765940694019872035275900046127880425992376939092045985759890732414052946523241382175871081948820663172192091363995598203609959197579227783708564282551640515107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G028082P05AtanShifted.lo = N3.frac (9401470339029355452221692041185555858031508878656303200956437454105297967461612517396540922720137011644496919143008161337508314407468312330553993216924121759024878515039544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_149a4c272f0e80d8
  have hBridge21 : q11EdgeS005G028082P05AtanShifted.hi = N3.frac (9401470339042765940694019872035275900046127880425992376939092045985759890732414052946523241382175871081948820663172192091363995598203609959197579227783708564282551640515107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7559aae3f9414e33
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9401470339029355452221692041185555858031508878656303200956437454105297967461612517396540922720137011644496919143008161337508314407468312330553993216924121759024878515039544609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9401470339029355452221692041185555858031508878656303200956437454105297967461612517396540922720137011644496919143008161337508314407468312330553993216924121759024878515039544609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G028082P05AtanSeries.lo) = q11EdgeS005G028082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9401470339042765940694019872035275900046127880425992376939092045985759890732414052946523241382175871081948820663172192091363995598203609959197579227783708564282551640515107551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9401470339042765940694019872035275900046127880425992376939092045985759890732414052946523241382175871081948820663172192091363995598203609959197579227783708564282551640515107551 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G028082P05AtanSeries.hi) = q11EdgeS005G028082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G028082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a471dc6d18e0a155 : q11EdgeS005G028082P05AtanPositive.lo = N3.frac (13759902639417730989278948755830122556883304933505934180948690280686857263452287599662082706317711480404728005334680902318865219861528485447906192750831235579202368091630904609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63ecac6d693a8b6a : q11EdgeS005G028082P05AtanPositive.hi = N3.frac (13759902639431141477825001526646183454165296000222422958837144193049324113444226565050010198409274622504538357509255109452151746395526754775854874422245526149503632979738188511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P05AtanPositive_exact : atanP q11EdgeS005G028082P05AtanMagnitude = q11EdgeS005G028082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082P05AtanMagnitude q11EdgeS005G028082P05AtanReduced q11EdgeS005G028082P05AtanShifted q11EdgeS005G028082P05AtanPositive
    q11EdgeS005G028082P05AtanReduced_exact q11EdgeS005G028082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P05AtanMagnitude = N3.frac (6662063438417381314643) (4935436284362500000000) := by simp only [q11EdgeS005G028082P05AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4935436284362500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4935436284362500000000 < (6662063438417381314643 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G028082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G028082P05AtanShifted.lo = N3.frac (9401470339029355452221692041185555858031508878656303200956437454105297967461612517396540922720137011644496919143008161337508314407468312330553993216924121759024878515039544609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_149a4c272f0e80d8
  have hBridge24 : q11EdgeS005G028082P05AtanShifted.hi = N3.frac (9401470339042765940694019872035275900046127880425992376939092045985759890732414052946523241382175871081948820663172192091363995598203609959197579227783708564282551640515107551) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7559aae3f9414e33
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9401470339042765940694019872035275900046127880425992376939092045985759890732414052946523241382175871081948820663172192091363995598203609959197579227783708564282551640515107551 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13759902639417730989278948755830122556883304933505934180948690280686857263452287599662082706317711480404728005334680902318865219861528485447906192750831235579202368091630904609 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082P05AtanShifted.hi) = N3.frac (13759902639417730989278948755830122556883304933505934180948690280686857263452287599662082706317711480404728005334680902318865219861528485447906192750831235579202368091630904609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9401470339029355452221692041185555858031508878656303200956437454105297967461612517396540922720137011644496919143008161337508314407468312330553993216924121759024878515039544609 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13759902639431141477825001526646183454165296000222422958837144193049324113444226565050010198409274622504538357509255109452151746395526754775854874422245526149503632979738188511 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082P05AtanShifted.lo) = N3.frac (13759902639431141477825001526646183454165296000222422958837144193049324113444226565050010198409274622504538357509255109452151746395526754775854874422245526149503632979738188511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G028082P05AtanPositive.lo = N3.frac (13759902639417730989278948755830122556883304933505934180948690280686857263452287599662082706317711480404728005334680902318865219861528485447906192750831235579202368091630904609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a471dc6d18e0a155
  have hBridge46 : q11EdgeS005G028082P05AtanPositive.hi = N3.frac (13759902639431141477825001526646183454165296000222422958837144193049324113444226565050010198409274622504538357509255109452151746395526754775854874422245526149503632979738188511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63ecac6d693a8b6a
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13759902639417730989278948755830122556883304933505934180948690280686857263452287599662082706317711480404728005334680902318865219861528485447906192750831235579202368091630904609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13759902639417730989278948755830122556883304933505934180948690280686857263452287599662082706317711480404728005334680902318865219861528485447906192750831235579202368091630904609 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082P05AtanShifted.hi) = q11EdgeS005G028082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13759902639431141477825001526646183454165296000222422958837144193049324113444226565050010198409274622504538357509255109452151746395526754775854874422245526149503632979738188511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13759902639431141477825001526646183454165296000222422958837144193049324113444226565050010198409274622504538357509255109452151746395526754775854874422245526149503632979738188511 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082P05AtanShifted.lo) = q11EdgeS005G028082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G028082P05AtanValue_exact : atanI q11EdgeS005G028082P05AtanArgument = q11EdgeS005G028082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G028082P05AtanArgument q11EdgeS005G028082P05AtanMagnitude q11EdgeS005G028082P05AtanPositive q11EdgeS005G028082P05AtanValue
    q11EdgeS005G028082P05AtanMagnitude_exact q11EdgeS005G028082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P05AtanArgument = N3.frac (-6662063438417381314643) (4935436284362500000000) := by simp only [q11EdgeS005G028082P05AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (4935436284362500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-6662063438417381314643 : Int) * 1 < (0 : Int) * 4935436284362500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G028082P05AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P05AtanPositive.lo = N3.frac (13759902639417730989278948755830122556883304933505934180948690280686857263452287599662082706317711480404728005334680902318865219861528485447906192750831235579202368091630904609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a471dc6d18e0a155
  have hBridge10 : q11EdgeS005G028082P05AtanPositive.hi = N3.frac (13759902639431141477825001526646183454165296000222422958837144193049324113444226565050010198409274622504538357509255109452151746395526754775854874422245526149503632979738188511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63ecac6d693a8b6a
  have hBridge11 : (-q11EdgeS005G028082P05AtanPositive.hi) = N3.frac (-13759902639431141477825001526646183454165296000222422958837144193049324113444226565050010198409274622504538357509255109452151746395526754775854874422245526149503632979738188511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (13759902639431141477825001526646183454165296000222422958837144193049324113444226565050010198409274622504538357509255109452151746395526754775854874422245526149503632979738188511) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1026055291197 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-13759902639431141477825001526646183454165296000222422958837144193049324113444226565050010198409274622504538357509255109452151746395526754775854874422245526149503632979738188511 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8828757035177441753902161624516695468239971523279741694909947640571364534269839302535481410036544548681451436631559842172764769415988083228944534635364792022387123960848318464 rfl
  have hInt14 : (-13759902639431141477825001526646183454165296000222422958837144193049324113444226565050010198409274622504538357509255109452151746395526754775854874422245526149503632979738188511 : Int) * 1099511627776 < ((-1026055291197 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5916230958090729299572251364843224912919892573121243649317538327017670151635017229936208720845490727204717632021034497688254362694952669779773817890979399977612876039151681535 rfl
  have hBridge15 : (rdn (-q11EdgeS005G028082P05AtanPositive.hi)) = N3.frac (-1026055291197) 1099511627776 := root129_rdn_cert (-1026055291197 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G028082P05AtanPositive.lo) = N3.frac (-13759902639417730989278948755830122556883304933505934180948690280686857263452287599662082706317711480404728005334680902318865219861528485447906192750831235579202368091630904609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (13759902639417730989278948755830122556883304933505934180948690280686857263452287599662082706317711480404728005334680902318865219861528485447906192750831235579202368091630904609) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1026055291195 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-13759902639417730989278948755830122556883304933505934180948690280686857263452287599662082706317711480404728005334680902318865219861528485447906192750831235579202368091630904609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8828757132451156279989933690021906942817299102249633688294037634458354160486462898719748485602184253157190172803424884317198151644755885750209175129211719856981350771029180415 rfl
  have hInt19 : (-13759902639417730989278948755830122556883304933505934180948690280686857263452287599662082706317711480404728005334680902318865219861528485447906192750831235579202368091630904609 : Int) * 1099511627776 ≤ (-1026055291195 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5916230860817014773484479299338013438342564994151351655933448333130680525418393633751941645279851022728978895849169455543820980466184867258509177397132472143018649228970819584 rfl
  have hBridge20 : (rup (-q11EdgeS005G028082P05AtanPositive.lo)) = N3.frac (-1026055291195) 1099511627776 := root129_rup_cert (-1026055291195 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G028082P05AtanValue.lo = N3.frac (-1026055291197) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G028082P05AtanValue.hi = N3.frac (-1026055291195) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1026055291197 : Int) * 1099511627776 = (-1026055291197 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G028082P05AtanPositive.hi)) = q11EdgeS005G028082P05AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1026055291195 : Int) * 1099511627776 = (-1026055291195 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G028082P05AtanPositive.lo)) = q11EdgeS005G028082P05AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G028082P05 : EV := ⟨⟨((127290736751 : Rat) / 549755813888), ((254581473505 : Rat) / 1099511627776)⟩, ⟨((62997627595 : Rat) / 2199023255552), ((62997627597 : Rat) / 2199023255552)⟩, ⟨((-1026055291197 : Rat) / 1099511627776), ((-1026055291195 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G028082P05AtU_exact : edge q11EdgeS005G028082P05U q11EdgeS005G028082Y = q11EdgeS005G028082P05 := by
  refine q11Edge082_exact q11EdgeS005G028082P05U q11EdgeS005G028082Y q11EdgeS005G028082P05LogArgument q11EdgeS005G028082P05AtanArgument q11EdgeS005G028082P05LogValue q11EdgeS005G028082P05AtanValue q11EdgeS005G028082P05
    q11EdgeS005G028082P05LogArgument_exact q11EdgeS005G028082P05AtanArgument_exact q11EdgeS005G028082P05LogValue_exact q11EdgeS005G028082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P05U = N3.frac (-6662063438417381314643) (8056904446368885402500) := by simp only [q11EdgeS005G028082P05U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (8056904446368885402500 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-6662063438417381314643 : Int) * 1 < (0 : Int) * 8056904446368885402500 := by decide +kernel
  have hBridge19 : q11EdgeS005G028082P05U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3222761778547554161 ≤ (1974174513745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G028082P05LogValue.lo = N3.frac (62997627595) (1099511627776) := by simp only [q11EdgeS005G028082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G028082P05LogValue.hi = N3.frac (62997627597) (1099511627776) := by simp only [q11EdgeS005G028082P05LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (62997627595 : Int) * (2199023255552 : Int) = (62997627595 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P05LogValue.lo) = N3.frac (62997627595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (62997627597 : Int) * (2199023255552 : Int) = (62997627597 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P05LogValue.hi) = N3.frac (62997627597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G028082P05AtanValue.lo = N3.frac (-1026055291197) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G028082P05AtanValue.hi = N3.frac (-1026055291195) (1099511627776) := by simp only [q11EdgeS005G028082P05AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((62997627597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2136025627955 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P05LogValue.hi) - (1 : Rat)) = N3.frac (-2136025627955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8056904446368885402500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3543464049065098112584631975936000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-6662063438417381314643 : Int) * (-2136025627955 : Int) * (3543464049065098112584631975936000 : Int) = (2846067647904306678799399502329013 : Int) * 8056904446368885402500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P05LogValue.hi) - (1 : Rat))) = N3.frac (2846067647904306678799399502329013) (3543464049065098112584631975936000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1974174513745000000 : Int) * (-1026055291197 : Int) * (55366625766642158009134874624 : Int) = (-31650190712098778968793203125 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G028082Y * q11EdgeS005G028082P05AtanValue.lo) = N3.frac (-31650190712098778968793203125) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3543464049065098112584631975936000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3543464049065098112584631975936000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2846067647904306678799399502329013 : Int) * 55366625766642158009134874624 + (-31650190712098778968793203125 : Int) * 3543464049065098112584631975936000) * (3543464049065098112584631975936000 : Int) = (820455442329984824796634502329013 : Int) * 3543464049065098112584631975936000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P05AtanValue.lo)) = N3.frac (820455442329984824796634502329013) (3543464049065098112584631975936000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((62997627595 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2136025627957 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P05LogValue.lo) - (1 : Rat)) = N3.frac (-2136025627957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8056904446368885402500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-6662063438417381314643 : Int) * (-2136025627957 : Int) * (17717320245325490562923159879680000 : Int) = (14230338239534857520873832274274351 : Int) * 8056904446368885402500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P05LogValue.lo) - (1 : Rat))) = N3.frac (14230338239534857520873832274274351) (17717320245325490562923159879680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1974174513745000000 : Int) * (-1026055291195 : Int) * (55366625766642158009134874624 : Int) = (-31650190712037086015238671875 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G028082Y * q11EdgeS005G028082P05AtanValue.hi) = N3.frac (-31650190712037086015238671875) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((14230338239534857520873832274274351 : Int) * 55366625766642158009134874624 + (-31650190712037086015238671875 : Int) * 17717320245325490562923159879680000) * (17717320245325490562923159879680000 : Int) = (4102277211682989995997457274274351 : Int) * 17717320245325490562923159879680000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P05AtanValue.hi)) = N3.frac (4102277211682989995997457274274351) (17717320245325490562923159879680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3543464049065098112584631975936000 : Nat) := by decide +kernel
  have hInt79 : (254581473502 : Int) * 3543464049065098112584631975936000 ≤ (820455442329984824796634502329013 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (820455442329984824796634502329013 : Int) * 1099511627776 < ((254581473502 : Int)+1) * 3543464049065098112584631975936000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P05AtanValue.lo))) = N3.frac (254581473502) 1099511627776 := root129_rdn_cert (254581473502 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17717320245325490562923159879680000 : Nat) := by decide +kernel
  have hInt83 : ((254581473505 : Int)-1) * 17717320245325490562923159879680000 < (4102277211682989995997457274274351 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4102277211682989995997457274274351 : Int) * 1099511627776 ≤ (254581473505 : Int) * 17717320245325490562923159879680000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P05AtanValue.hi))) = N3.frac (254581473505) 1099511627776 := root129_rup_cert (254581473505 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G028082P05.g.lo = N3.frac (127290736751) (549755813888) := by simp only [q11EdgeS005G028082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (254581473502 : Int) * 549755813888 = (127290736751 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P05AtanValue.lo))) = q11EdgeS005G028082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G028082P05.g.hi = N3.frac (254581473505) (1099511627776) := by simp only [q11EdgeS005G028082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (254581473505 : Int) * 1099511627776 = (254581473505 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G028082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P05AtanValue.hi))) = q11EdgeS005G028082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G028082P05.l.lo = N3.frac (62997627595) (2199023255552) := by simp only [q11EdgeS005G028082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (62997627595 : Int) * 2199023255552 = (62997627595 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P05LogValue.lo) = q11EdgeS005G028082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G028082P05.l.hi = N3.frac (62997627597) (2199023255552) := by simp only [q11EdgeS005G028082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (62997627597 : Int) * 2199023255552 = (62997627597 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P05LogValue.hi) = q11EdgeS005G028082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G028082P05.a.lo = N3.frac (-1026055291197) (1099511627776) := by simp only [q11EdgeS005G028082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1026055291197 : Int) * 1099511627776 = (-1026055291197 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G028082P05AtanValue.lo = q11EdgeS005G028082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G028082P05.a.hi = N3.frac (-1026055291195) (1099511627776) := by simp only [q11EdgeS005G028082P05, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1026055291195 : Int) * 1099511627776 = (-1026055291195 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G028082P05AtanValue.hi = q11EdgeS005G028082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G028082P05_exact : edge (q11EdgeS005G028082X - pinnedEdge 5) q11EdgeS005G028082Y = q11EdgeS005G028082P05 := by
  rw [q11EdgeS005G028082P05U_exact]
  exact q11EdgeS005G028082P05AtU_exact

end Li2Lean.P0.Q11Data
end
