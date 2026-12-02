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

def q11EdgeS005G028082P01U : Rat := ((-2633611215232938613393 : Rat) / 8056904446368885402500)
def q11EdgeS005G028082P01LogArgument : Rat := ((31294439350002635676362374652599453518972449 : Rat) / 64913709257918715795069575470177587006250000)
def q11EdgeS005G028082P01AtanArgument : Rat := ((-376230173604705516199 : Rat) / 705062326337500000000)
theorem q11EdgeS005G028082P01U_exact : q11EdgeS005G028082X - pinnedEdge 1 = q11EdgeS005G028082P01U := by
  have hBridge1 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8056904446368885402500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((775455904310786825089 : Int) * 32 - (12 : Int) * 16113808892737770805000) * (8056904446368885402500 : Int) = (-2633611215232938613393 : Int) * 16113808892737770805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082X - pinnedEdge 1) = N3.frac (-2633611215232938613393) (8056904446368885402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G028082P01U = N3.frac (-2633611215232938613393) (8056904446368885402500) := by simp only [q11EdgeS005G028082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8056904446368885402500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8056904446368885402500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-2633611215232938613393 : Int) * 8056904446368885402500 = (-2633611215232938613393 : Int) * 8056904446368885402500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G028082X - pinnedEdge 1) = q11EdgeS005G028082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G028082P01LogArgument_exact : q11EdgeS005G028082P01U ^ 2 + q11EdgeS005G028082Y ^ 2 = q11EdgeS005G028082P01LogArgument := by
  have hBridge1 : q11EdgeS005G028082P01U = N3.frac (-2633611215232938613393) (8056904446368885402500) := by simp only [q11EdgeS005G028082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8056904446368885402500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8056904446368885402500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2633611215232938613393 : Int) * (-2633611215232938613393 : Int) * (64913709257918715795069575470177587006250000 : Int) = (6935908033000715714330968402599453518972449 : Int) * 8056904446368885402500 * 8056904446368885402500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P01U * q11EdgeS005G028082P01U) = N3.frac (6935908033000715714330968402599453518972449) (64913709257918715795069575470177587006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P01U ^ 2) = (q11EdgeS005G028082P01U * q11EdgeS005G028082P01U) := pow_two q11EdgeS005G028082P01U
  have hBridge8 : (q11EdgeS005G028082P01U ^ 2) = N3.frac (6935908033000715714330968402599453518972449) (64913709257918715795069575470177587006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6935908033000715714330968402599453518972449 : Int) * 10386193481266994527211132075228413921 + (3897365010720307193925025000000000000 : Int) * 64913709257918715795069575470177587006250000) * (64913709257918715795069575470177587006250000 : Int) = (31294439350002635676362374652599453518972449 : Int) * 64913709257918715795069575470177587006250000 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G028082P01U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = N3.frac (31294439350002635676362374652599453518972449) (64913709257918715795069575470177587006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082P01LogArgument = N3.frac (31294439350002635676362374652599453518972449) (64913709257918715795069575470177587006250000) := by simp only [q11EdgeS005G028082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31294439350002635676362374652599453518972449 : Int) * 64913709257918715795069575470177587006250000 = (31294439350002635676362374652599453518972449 : Int) * 64913709257918715795069575470177587006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G028082P01U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = q11EdgeS005G028082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G028082P01AtanArgument_exact : q11EdgeS005G028082P01U / q11EdgeS005G028082Y = q11EdgeS005G028082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G028082P01U = N3.frac (-2633611215232938613393) (8056904446368885402500) := by simp only [q11EdgeS005G028082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8056904446368885402500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (705062326337500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1974174513745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2633611215232938613393 : Int) * 3222761778547554161 * (705062326337500000000 : Int) = (-376230173604705516199 : Int) * 8056904446368885402500 * (1974174513745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P01U / q11EdgeS005G028082Y) = N3.frac (-376230173604705516199) (705062326337500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G028082P01AtanArgument = N3.frac (-376230173604705516199) (705062326337500000000) := by simp only [q11EdgeS005G028082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (705062326337500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (705062326337500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-376230173604705516199 : Int) * 705062326337500000000 = (-376230173604705516199 : Int) * 705062326337500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P01U / q11EdgeS005G028082Y) = q11EdgeS005G028082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G028082P01LogK : Int := -1
def q11EdgeS005G028082P01LogDown : Rat := ((1060133532451 : Rat) / 1099511627776)
def q11EdgeS005G028082P01LogUp : Rat := ((265033383113 : Rat) / 274877906944)
def q11EdgeS005G028082P01LogY : Rat := ((-39378095325 : Rat) / 2159645160227)
theorem q11EdgeS005G028082P01LogK_exact : logRed q11EdgeS005G028082P01LogArgument = q11EdgeS005G028082P01LogK := by
  have hBridge1 : q11EdgeS005G028082P01LogArgument = N3.frac (31294439350002635676362374652599453518972449) (64913709257918715795069575470177587006250000) := by simp only [q11EdgeS005G028082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (64913709257918715795069575470177587006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-18235722023743762834350056233801492309099951 : Int) * 31294439350002635676362374652599453518972449 + (8791312396093597210230340111960888571249049 : Int) * 64913709257918715795069575470177587006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G028082P01LogArgument.num = (31294439350002635676362374652599453518972449 : Int) ∧ q11EdgeS005G028082P01LogArgument.den = (64913709257918715795069575470177587006250000 : Nat) := N3.canonical hInt2 (-18235722023743762834350056233801492309099951) (8791312396093597210230340111960888571249049) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 31294439350002635676362374652599453518972449 := by decide +kernel
  have hInt6 : (31294439350002635676362374652599453518972449 : Nat) < 2 ^ (144 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 31294439350002635676362374652599453518972449 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 64913709257918715795069575470177587006250000 := by decide +kernel
  have hInt9 : (64913709257918715795069575470177587006250000 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 64913709257918715795069575470177587006250000 = 145 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32456854628959357897534787735088793503125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31294439350002635676362374652599453518972449 : Int) * 2 * (32456854628959357897534787735088793503125000 : Int) = (31294439350002635676362374652599453518972449 : Int) * 64913709257918715795069575470177587006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G028082P01LogArgument / pow2z (-1 : Int)) = N3.frac (31294439350002635676362374652599453518972449) (32456854628959357897534787735088793503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (32456854628959357897534787735088793503125000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (31294439350002635676362374652599453518972449 : Int) * 3 ≤ (4 : Int) * 32456854628959357897534787735088793503125000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G028082P01LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (32456854628959357897534787735088793503125000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 32456854628959357897534787735088793503125000 ≤ (31294439350002635676362374652599453518972449 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G028082P01LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (144 : Int) - 145 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G028082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G028082P01LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 31294439350002635676362374652599453518972449 : Int) - (Nat.log2 64913709257918715795069575470177587006250000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G028082P01LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G028082P01LogDown_exact : rdn (q11EdgeS005G028082P01LogArgument / pow2z q11EdgeS005G028082P01LogK) = q11EdgeS005G028082P01LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G028082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G028082P01LogK]
  have hBridge9 : pow2z q11EdgeS005G028082P01LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G028082P01LogArgument = N3.frac (31294439350002635676362374652599453518972449) (64913709257918715795069575470177587006250000) := by simp only [q11EdgeS005G028082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32456854628959357897534787735088793503125000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (31294439350002635676362374652599453518972449 : Int) * 2 * (32456854628959357897534787735088793503125000 : Int) = (31294439350002635676362374652599453518972449 : Int) * 64913709257918715795069575470177587006250000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082P01LogArgument / pow2z q11EdgeS005G028082P01LogK) = N3.frac (31294439350002635676362374652599453518972449) (32456854628959357897534787735088793503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (32456854628959357897534787735088793503125000 : Nat) := by decide +kernel
  have hInt18 : (1060133532451 : Int) * 32456854628959357897534787735088793503125000 ≤ (31294439350002635676362374652599453518972449 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (31294439350002635676362374652599453518972449 : Int) * 1099511627776 < ((1060133532451 : Int)+1) * 32456854628959357897534787735088793503125000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G028082P01LogArgument / pow2z q11EdgeS005G028082P01LogK)) = N3.frac (1060133532451) 1099511627776 := root129_rdn_cert (1060133532451 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G028082P01LogDown = N3.frac (1060133532451) (1099511627776) := by simp only [q11EdgeS005G028082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1060133532451 : Int) * 1099511627776 = (1060133532451 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G028082P01LogArgument / pow2z q11EdgeS005G028082P01LogK)) = q11EdgeS005G028082P01LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G028082P01LogUp_exact : rup (q11EdgeS005G028082P01LogArgument / pow2z q11EdgeS005G028082P01LogK) = q11EdgeS005G028082P01LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G028082P01LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G028082P01LogK]
  have hBridge16 : pow2z q11EdgeS005G028082P01LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G028082P01LogArgument = N3.frac (31294439350002635676362374652599453518972449) (64913709257918715795069575470177587006250000) := by simp only [q11EdgeS005G028082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (64913709257918715795069575470177587006250000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32456854628959357897534787735088793503125000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31294439350002635676362374652599453518972449 : Int) * 2 * (32456854628959357897534787735088793503125000 : Int) = (31294439350002635676362374652599453518972449 : Int) * 64913709257918715795069575470177587006250000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G028082P01LogArgument / pow2z q11EdgeS005G028082P01LogK) = N3.frac (31294439350002635676362374652599453518972449) (32456854628959357897534787735088793503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (32456854628959357897534787735088793503125000 : Nat) := by decide +kernel
  have hInt25 : ((1060133532452 : Int)-1) * 32456854628959357897534787735088793503125000 < (31294439350002635676362374652599453518972449 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (31294439350002635676362374652599453518972449 : Int) * 1099511627776 ≤ (1060133532452 : Int) * 32456854628959357897534787735088793503125000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G028082P01LogArgument / pow2z q11EdgeS005G028082P01LogK)) = N3.frac (1060133532452) 1099511627776 := root129_rup_cert (1060133532452 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G028082P01LogUp = N3.frac (265033383113) (274877906944) := by simp only [q11EdgeS005G028082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1060133532452 : Int) * 274877906944 = (265033383113 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G028082P01LogArgument / pow2z q11EdgeS005G028082P01LogK)) = q11EdgeS005G028082P01LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G028082P01LogY_exact : logCoordinate q11EdgeS005G028082P01LogDown = q11EdgeS005G028082P01LogY := by
  have hBridge1 : q11EdgeS005G028082P01LogDown = N3.frac (1060133532451) (1099511627776) := by simp only [q11EdgeS005G028082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1060133532451 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-39378095325 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082P01LogDown - (1 : Rat)) = N3.frac (-39378095325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1060133532451 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2159645160227 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P01LogDown + (1 : Rat)) = N3.frac (2159645160227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-39378095325 : Int) * 1099511627776 * (2159645160227 : Int) = (-39378095325 : Int) * 1099511627776 * (2159645160227 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G028082P01LogDown - (1 : Rat)) / (q11EdgeS005G028082P01LogDown + (1 : Rat))) = N3.frac (-39378095325) (2159645160227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G028082P01LogDown = ((q11EdgeS005G028082P01LogDown - (1 : Rat)) / (q11EdgeS005G028082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G028082P01LogDown = N3.frac (-39378095325) (2159645160227) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G028082P01LogY = N3.frac (-39378095325) (2159645160227) := by simp only [q11EdgeS005G028082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-39378095325 : Int) * 2159645160227 = (-39378095325 : Int) * 2159645160227 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G028082P01LogDown = q11EdgeS005G028082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G028082P01LogH0 : Rat := ((169966317565778013871991414901894278040392742945287786931193937973879295859512480705703420166675068738902131008455671705380348 : Rat) / 169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973)
def q11EdgeS005G028082P01LogH1 : Rat := ((36444884037221986591899106872335494673752954279869582230482782923606916855325977197156240189483770637 : Rat) / 109312841382104646727402588782314287950435408818591820253006929806493686613492518036442742483367875911)
def q11EdgeS005G028082P01LogH2 : Rat := ((7814267531738144532620017676582407744751216360271645823651524459110262271328 : Rat) / 39062059025107393317916800416822176990597256801799029651251487049448300122265)
def q11EdgeS005G028082P01LogH3 : Rat := ((239350646023109388791796502367260131480947324203751 : Rat) / 1675021272145725895189933964676586837112810283553757)
def q11EdgeS005G028082P01LogH4 : Rat := ((51318695108533772611307444 : Rat) / 461742654591098545766461371)
def q11EdgeS005G028082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P01LogP1 : Rat := ((1550634391424786855625 : Rat) / 4664067218091904502691529)
def q11EdgeS005G028082P01LogP2 : Rat := ((2404467015869319095534197471461774594140625 : Rat) / 21753523014879557080388752788007621261205328357841)
def q11EdgeS005G028082P01LogP3 : Rat := ((3728449247853494934413496150335609451124593117461881642822265625 : Rat) / 101459893571707515111472208874862797378174692991685791301951914414151428889)
def q11EdgeS005G028082P01LogP4 : Rat := ((5781461630403508407198938939112876840122533541029544337405932362512488940582275390625 : Rat) / 473215763558894574577500384339022891560326445102129092004359003491314660664469775049535681746181281)
def q11EdgeS005G028082P01LogP5 : Rat := ((8964933236806500250155998933959771245023541442634957859243483513044934595767139587598616204166412353515625 : Rat) / 2207110129899369857020648120283203106168578203276348926093999240882391281437715487699386119098264830629689899494282057068649)
def q11EdgeS005G028082P01LogP6 : Rat := ((13901333793819292100793081819781901805914014222981360913897462841701393415320096108497675050306791904417601208746433258056640625 : Rat) / 10294110003582215947861189604768683690584134833979158689550344978680840671137192127327423283186501877696966459614035697507461847258293142800423774321)
theorem q11EdgeS005G028082P01LogH6_exact : hsum (q11EdgeS005G028082P01LogY ^ 2) 6 0 = q11EdgeS005G028082P01LogH6 := by
  have hBridge1 : q11EdgeS005G028082P01LogY = N3.frac (-39378095325) (2159645160227) := by simp only [q11EdgeS005G028082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-39378095325 : Int) * (-39378095325 : Int) * (4664067218091904502691529 : Int) = (1550634391424786855625 : Int) * 2159645160227 * 2159645160227 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) = N3.frac (1550634391424786855625) (4664067218091904502691529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P01LogY ^ 2) = (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) := pow_two q11EdgeS005G028082P01LogY
  have hBridge8 : (q11EdgeS005G028082P01LogY ^ 2) = N3.frac (1550634391424786855625) (4664067218091904502691529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G028082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G028082P01LogH5_exact : hsum (q11EdgeS005G028082P01LogY ^ 2) 5 1 = q11EdgeS005G028082P01LogH5 := by
  have hBridge1 : q11EdgeS005G028082P01LogY = N3.frac (-39378095325) (2159645160227) := by simp only [q11EdgeS005G028082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-39378095325 : Int) * (-39378095325 : Int) * (4664067218091904502691529 : Int) = (1550634391424786855625 : Int) * 2159645160227 * 2159645160227 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) = N3.frac (1550634391424786855625) (4664067218091904502691529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P01LogY ^ 2) = (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) := pow_two q11EdgeS005G028082P01LogY
  have hBridge8 : (q11EdgeS005G028082P01LogY ^ 2) = N3.frac (1550634391424786855625) (4664067218091904502691529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1550634391424786855625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4664067218091904502691529 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH6)) = q11EdgeS005G028082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P01LogY ^ 2) 5 0 q11EdgeS005G028082P01LogH6 q11EdgeS005G028082P01LogH5 q11EdgeS005G028082P01LogH6_exact hBridge32
theorem q11EdgeS005G028082P01LogH4_exact : hsum (q11EdgeS005G028082P01LogY ^ 2) 4 2 = q11EdgeS005G028082P01LogH4 := by
  have hBridge1 : q11EdgeS005G028082P01LogY = N3.frac (-39378095325) (2159645160227) := by simp only [q11EdgeS005G028082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-39378095325 : Int) * (-39378095325 : Int) * (4664067218091904502691529 : Int) = (1550634391424786855625 : Int) * 2159645160227 * 2159645160227 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) = N3.frac (1550634391424786855625) (4664067218091904502691529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P01LogY ^ 2) = (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) := pow_two q11EdgeS005G028082P01LogY
  have hBridge8 : (q11EdgeS005G028082P01LogY ^ 2) = N3.frac (1550634391424786855625) (4664067218091904502691529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P01LogH4 = N3.frac (51318695108533772611307444) (461742654591098545766461371) := by simp only [q11EdgeS005G028082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51304739399010949529606819 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1550634391424786855625 : Int) * (1 : Int) * (51304739399010949529606819 : Int) = (1550634391424786855625 : Int) * 4664067218091904502691529 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH5) = N3.frac (1550634391424786855625) (51304739399010949529606819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51304739399010949529606819 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (461742654591098545766461371 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51304739399010949529606819 + (1550634391424786855625 : Int) * 9) * (461742654591098545766461371 : Int) = (51318695108533772611307444 : Int) * 9 * 51304739399010949529606819 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH5)) = N3.frac (51318695108533772611307444) (461742654591098545766461371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (461742654591098545766461371 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (461742654591098545766461371 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51318695108533772611307444 : Int) * 461742654591098545766461371 = (51318695108533772611307444 : Int) * 461742654591098545766461371 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH5)) = q11EdgeS005G028082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P01LogY ^ 2) 4 1 q11EdgeS005G028082P01LogH5 q11EdgeS005G028082P01LogH4 q11EdgeS005G028082P01LogH5_exact hBridge32
theorem q11EdgeS005G028082P01LogH3_exact : hsum (q11EdgeS005G028082P01LogY ^ 2) 3 3 = q11EdgeS005G028082P01LogH3 := by
  have hBridge1 : q11EdgeS005G028082P01LogY = N3.frac (-39378095325) (2159645160227) := by simp only [q11EdgeS005G028082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-39378095325 : Int) * (-39378095325 : Int) * (4664067218091904502691529 : Int) = (1550634391424786855625 : Int) * 2159645160227 * 2159645160227 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) = N3.frac (1550634391424786855625) (4664067218091904502691529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P01LogY ^ 2) = (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) := pow_two q11EdgeS005G028082P01LogY
  have hBridge8 : (q11EdgeS005G028082P01LogY ^ 2) = N3.frac (1550634391424786855625) (4664067218091904502691529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P01LogH3 = N3.frac (239350646023109388791796502367260131480947324203751) (1675021272145725895189933964676586837112810283553757) := by simp only [q11EdgeS005G028082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P01LogH4 = N3.frac (51318695108533772611307444) (461742654591098545766461371) := by simp only [q11EdgeS005G028082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (461742654591098545766461371 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (239288753163675127884276280668083833873258611936251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1550634391424786855625 : Int) * (51318695108533772611307444 : Int) * (239288753163675127884276280668083833873258611936251 : Int) = (8841837062037272502888814168042515384101752500 : Int) * 4664067218091904502691529 * 461742654591098545766461371 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH4) = N3.frac (8841837062037272502888814168042515384101752500) (239288753163675127884276280668083833873258611936251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (239288753163675127884276280668083833873258611936251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1675021272145725895189933964676586837112810283553757 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 239288753163675127884276280668083833873258611936251 + (8841837062037272502888814168042515384101752500 : Int) * 7) * (1675021272145725895189933964676586837112810283553757 : Int) = (239350646023109388791796502367260131480947324203751 : Int) * 7 * 239288753163675127884276280668083833873258611936251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH4)) = N3.frac (239350646023109388791796502367260131480947324203751) (1675021272145725895189933964676586837112810283553757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1675021272145725895189933964676586837112810283553757 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1675021272145725895189933964676586837112810283553757 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (239350646023109388791796502367260131480947324203751 : Int) * 1675021272145725895189933964676586837112810283553757 = (239350646023109388791796502367260131480947324203751 : Int) * 1675021272145725895189933964676586837112810283553757 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH4)) = q11EdgeS005G028082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P01LogY ^ 2) 3 2 q11EdgeS005G028082P01LogH4 q11EdgeS005G028082P01LogH3 q11EdgeS005G028082P01LogH4_exact hBridge32
theorem q11EdgeS005G028082P01LogH2_exact : hsum (q11EdgeS005G028082P01LogY ^ 2) 2 4 = q11EdgeS005G028082P01LogH2 := by
  have hBridge1 : q11EdgeS005G028082P01LogY = N3.frac (-39378095325) (2159645160227) := by simp only [q11EdgeS005G028082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-39378095325 : Int) * (-39378095325 : Int) * (4664067218091904502691529 : Int) = (1550634391424786855625 : Int) * 2159645160227 * 2159645160227 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) = N3.frac (1550634391424786855625) (4664067218091904502691529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P01LogY ^ 2) = (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) := pow_two q11EdgeS005G028082P01LogY
  have hBridge8 : (q11EdgeS005G028082P01LogY ^ 2) = N3.frac (1550634391424786855625) (4664067218091904502691529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P01LogH2 = N3.frac (7814267531738144532620017676582407744751216360271645823651524459110262271328) (39062059025107393317916800416822176990597256801799029651251487049448300122265) := by simp only [q11EdgeS005G028082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P01LogH3 = N3.frac (239350646023109388791796502367260131480947324203751) (1675021272145725895189933964676586837112810283553757) := by simp only [q11EdgeS005G028082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1675021272145725895189933964676586837112810283553757 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7812411805021478663583360083364435398119451360359805930250297409889660024453 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1550634391424786855625 : Int) * (239350646023109388791796502367260131480947324203751 : Int) * (7812411805021478663583360083364435398119451360359805930250297409889660024453 : Int) = (371145343333173807331518643594469326352999982367978680245409844120449375 : Int) * 4664067218091904502691529 * 1675021272145725895189933964676586837112810283553757 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH3) = N3.frac (371145343333173807331518643594469326352999982367978680245409844120449375) (7812411805021478663583360083364435398119451360359805930250297409889660024453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7812411805021478663583360083364435398119451360359805930250297409889660024453 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (39062059025107393317916800416822176990597256801799029651251487049448300122265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7812411805021478663583360083364435398119451360359805930250297409889660024453 + (371145343333173807331518643594469326352999982367978680245409844120449375 : Int) * 5) * (39062059025107393317916800416822176990597256801799029651251487049448300122265 : Int) = (7814267531738144532620017676582407744751216360271645823651524459110262271328 : Int) * 5 * 7812411805021478663583360083364435398119451360359805930250297409889660024453 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH3)) = N3.frac (7814267531738144532620017676582407744751216360271645823651524459110262271328) (39062059025107393317916800416822176990597256801799029651251487049448300122265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39062059025107393317916800416822176990597256801799029651251487049448300122265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (39062059025107393317916800416822176990597256801799029651251487049448300122265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7814267531738144532620017676582407744751216360271645823651524459110262271328 : Int) * 39062059025107393317916800416822176990597256801799029651251487049448300122265 = (7814267531738144532620017676582407744751216360271645823651524459110262271328 : Int) * 39062059025107393317916800416822176990597256801799029651251487049448300122265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH3)) = q11EdgeS005G028082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P01LogY ^ 2) 2 3 q11EdgeS005G028082P01LogH3 q11EdgeS005G028082P01LogH2 q11EdgeS005G028082P01LogH3_exact hBridge32
theorem q11EdgeS005G028082P01LogH1_exact : hsum (q11EdgeS005G028082P01LogY ^ 2) 1 5 = q11EdgeS005G028082P01LogH1 := by
  have hBridge1 : q11EdgeS005G028082P01LogY = N3.frac (-39378095325) (2159645160227) := by simp only [q11EdgeS005G028082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-39378095325 : Int) * (-39378095325 : Int) * (4664067218091904502691529 : Int) = (1550634391424786855625 : Int) * 2159645160227 * 2159645160227 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) = N3.frac (1550634391424786855625) (4664067218091904502691529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P01LogY ^ 2) = (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) := pow_two q11EdgeS005G028082P01LogY
  have hBridge8 : (q11EdgeS005G028082P01LogY ^ 2) = N3.frac (1550634391424786855625) (4664067218091904502691529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P01LogH1 = N3.frac (36444884037221986591899106872335494673752954279869582230482782923606916855325977197156240189483770637) (109312841382104646727402588782314287950435408818591820253006929806493686613492518036442742483367875911) := by simp only [q11EdgeS005G028082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P01LogH2 = N3.frac (7814267531738144532620017676582407744751216360271645823651524459110262271328) (39062059025107393317916800416822176990597256801799029651251487049448300122265) := by simp only [q11EdgeS005G028082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (39062059025107393317916800416822176990597256801799029651251487049448300122265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (36437613794034882242467529594104762650145136272863940084335643268831228871164172678814247494455958637 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1550634391424786855625 : Int) * (7814267531738144532620017676582407744751216360271645823651524459110262271328 : Int) * (36437613794034882242467529594104762650145136272863940084335643268831228871164172678814247494455958637 : Int) = (2423414395701449810525759410244007869272669001880715382379884925229328053934839447330898342604000 : Int) * 4664067218091904502691529 * 39062059025107393317916800416822176990597256801799029651251487049448300122265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH2) = N3.frac (2423414395701449810525759410244007869272669001880715382379884925229328053934839447330898342604000) (36437613794034882242467529594104762650145136272863940084335643268831228871164172678814247494455958637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (36437613794034882242467529594104762650145136272863940084335643268831228871164172678814247494455958637 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (109312841382104646727402588782314287950435408818591820253006929806493686613492518036442742483367875911 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 36437613794034882242467529594104762650145136272863940084335643268831228871164172678814247494455958637 + (2423414395701449810525759410244007869272669001880715382379884925229328053934839447330898342604000 : Int) * 3) * (109312841382104646727402588782314287950435408818591820253006929806493686613492518036442742483367875911 : Int) = (36444884037221986591899106872335494673752954279869582230482782923606916855325977197156240189483770637 : Int) * 3 * 36437613794034882242467529594104762650145136272863940084335643268831228871164172678814247494455958637 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH2)) = N3.frac (36444884037221986591899106872335494673752954279869582230482782923606916855325977197156240189483770637) (109312841382104646727402588782314287950435408818591820253006929806493686613492518036442742483367875911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109312841382104646727402588782314287950435408818591820253006929806493686613492518036442742483367875911 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (109312841382104646727402588782314287950435408818591820253006929806493686613492518036442742483367875911 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (36444884037221986591899106872335494673752954279869582230482782923606916855325977197156240189483770637 : Int) * 109312841382104646727402588782314287950435408818591820253006929806493686613492518036442742483367875911 = (36444884037221986591899106872335494673752954279869582230482782923606916855325977197156240189483770637 : Int) * 109312841382104646727402588782314287950435408818591820253006929806493686613492518036442742483367875911 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH2)) = q11EdgeS005G028082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P01LogY ^ 2) 1 4 q11EdgeS005G028082P01LogH2 q11EdgeS005G028082P01LogH1 q11EdgeS005G028082P01LogH2_exact hBridge32
theorem q11EdgeS005G028082P01LogH0_exact : hsum (q11EdgeS005G028082P01LogY ^ 2) 0 6 = q11EdgeS005G028082P01LogH0 := by
  have hBridge1 : q11EdgeS005G028082P01LogY = N3.frac (-39378095325) (2159645160227) := by simp only [q11EdgeS005G028082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-39378095325 : Int) * (-39378095325 : Int) * (4664067218091904502691529 : Int) = (1550634391424786855625 : Int) * 2159645160227 * 2159645160227 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) = N3.frac (1550634391424786855625) (4664067218091904502691529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P01LogY ^ 2) = (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) := pow_two q11EdgeS005G028082P01LogY
  have hBridge8 : (q11EdgeS005G028082P01LogY ^ 2) = N3.frac (1550634391424786855625) (4664067218091904502691529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P01LogH0 = N3.frac (169966317565778013871991414901894278040392742945287786931193937973879295859512480705703420166675068738902131008455671705380348) (169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973) := by simp only [q11EdgeS005G028082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P01LogH1 = N3.frac (36444884037221986591899106872335494673752954279869582230482782923606916855325977197156240189483770637) (109312841382104646727402588782314287950435408818591820253006929806493686613492518036442742483367875911) := by simp only [q11EdgeS005G028082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (109312841382104646727402588782314287950435408818591820253006929806493686613492518036442742483367875911 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1550634391424786855625 : Int) * (36444884037221986591899106872335494673752954279869582230482782923606916855325977197156240189483770637 : Int) * (169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973 : Int) = (18837563526534881401509640087638865412221293008919621955996425935167188808388152850688996108676780416008747395953311094375 : Int) * 4664067218091904502691529 * 109312841382104646727402588782314287950435408818591820253006929806493686613492518036442742483367875911 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH1) = N3.frac (18837563526534881401509640087638865412221293008919621955996425935167188808388152850688996108676780416008747395953311094375) (169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973 + (18837563526534881401509640087638865412221293008919621955996425935167188808388152850688996108676780416008747395953311094375 : Int) * 1) * (169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973 : Int) = (169966317565778013871991414901894278040392742945287786931193937973879295859512480705703420166675068738902131008455671705380348 : Int) * 1 * 169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH1)) = N3.frac (169966317565778013871991414901894278040392742945287786931193937973879295859512480705703420166675068738902131008455671705380348) (169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (169966317565778013871991414901894278040392742945287786931193937973879295859512480705703420166675068738902131008455671705380348 : Int) * 169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973 = (169966317565778013871991414901894278040392742945287786931193937973879295859512480705703420166675068738902131008455671705380348 : Int) * 169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P01LogY ^ 2) * q11EdgeS005G028082P01LogH1)) = q11EdgeS005G028082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P01LogY ^ 2) 0 5 q11EdgeS005G028082P01LogH1 q11EdgeS005G028082P01LogH0 q11EdgeS005G028082P01LogH1_exact hBridge32
theorem q11EdgeS005G028082P01LogP0_exact : (q11EdgeS005G028082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P01LogP0 := by
  have hBridge1 : q11EdgeS005G028082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G028082P01LogP1_exact : (q11EdgeS005G028082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P01LogP1 := by
  have hBridge1 : q11EdgeS005G028082P01LogP1 = N3.frac (1550634391424786855625) (4664067218091904502691529) := by simp only [q11EdgeS005G028082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P01LogY = N3.frac (-39378095325) (2159645160227) := by simp only [q11EdgeS005G028082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-39378095325 : Int) * (-39378095325 : Int) * (4664067218091904502691529 : Int) = (1550634391424786855625 : Int) * 2159645160227 * 2159645160227 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) = N3.frac (1550634391424786855625) (4664067218091904502691529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P01LogY ^ 2) = (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) := pow_two q11EdgeS005G028082P01LogY
  have hBridge10 : (q11EdgeS005G028082P01LogY ^ 2) = N3.frac (1550634391424786855625) (4664067218091904502691529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1550634391424786855625 : Int) * (4664067218091904502691529 : Int) = (1550634391424786855625 : Int) * 1 * 4664067218091904502691529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P01LogP0 * (q11EdgeS005G028082P01LogY ^ 2)) = N3.frac (1550634391424786855625) (4664067218091904502691529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1550634391424786855625 : Int) * 4664067218091904502691529 = (1550634391424786855625 : Int) * 4664067218091904502691529 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P01LogP0 * (q11EdgeS005G028082P01LogY ^ 2)) = q11EdgeS005G028082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P01LogY ^ 2) 0 q11EdgeS005G028082P01LogP0 q11EdgeS005G028082P01LogP1 q11EdgeS005G028082P01LogP0_exact hBridge19
theorem q11EdgeS005G028082P01LogP2_exact : (q11EdgeS005G028082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P01LogP2 := by
  have hBridge1 : q11EdgeS005G028082P01LogP2 = N3.frac (2404467015869319095534197471461774594140625) (21753523014879557080388752788007621261205328357841) := by simp only [q11EdgeS005G028082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P01LogP1 = N3.frac (1550634391424786855625) (4664067218091904502691529) := by simp only [q11EdgeS005G028082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P01LogY = N3.frac (-39378095325) (2159645160227) := by simp only [q11EdgeS005G028082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-39378095325 : Int) * (-39378095325 : Int) * (4664067218091904502691529 : Int) = (1550634391424786855625 : Int) * 2159645160227 * 2159645160227 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) = N3.frac (1550634391424786855625) (4664067218091904502691529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P01LogY ^ 2) = (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) := pow_two q11EdgeS005G028082P01LogY
  have hBridge10 : (q11EdgeS005G028082P01LogY ^ 2) = N3.frac (1550634391424786855625) (4664067218091904502691529) := hBridge9.trans hBridge8
  have hInt11 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21753523014879557080388752788007621261205328357841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1550634391424786855625 : Int) * (1550634391424786855625 : Int) * (21753523014879557080388752788007621261205328357841 : Int) = (2404467015869319095534197471461774594140625 : Int) * 4664067218091904502691529 * 4664067218091904502691529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P01LogP1 * (q11EdgeS005G028082P01LogY ^ 2)) = N3.frac (2404467015869319095534197471461774594140625) (21753523014879557080388752788007621261205328357841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21753523014879557080388752788007621261205328357841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21753523014879557080388752788007621261205328357841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2404467015869319095534197471461774594140625 : Int) * 21753523014879557080388752788007621261205328357841 = (2404467015869319095534197471461774594140625 : Int) * 21753523014879557080388752788007621261205328357841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P01LogP1 * (q11EdgeS005G028082P01LogY ^ 2)) = q11EdgeS005G028082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P01LogY ^ 2) 1 q11EdgeS005G028082P01LogP1 q11EdgeS005G028082P01LogP2 q11EdgeS005G028082P01LogP1_exact hBridge19
theorem q11EdgeS005G028082P01LogP3_exact : (q11EdgeS005G028082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P01LogP3 := by
  have hBridge1 : q11EdgeS005G028082P01LogP3 = N3.frac (3728449247853494934413496150335609451124593117461881642822265625) (101459893571707515111472208874862797378174692991685791301951914414151428889) := by simp only [q11EdgeS005G028082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P01LogP2 = N3.frac (2404467015869319095534197471461774594140625) (21753523014879557080388752788007621261205328357841) := by simp only [q11EdgeS005G028082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P01LogY = N3.frac (-39378095325) (2159645160227) := by simp only [q11EdgeS005G028082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-39378095325 : Int) * (-39378095325 : Int) * (4664067218091904502691529 : Int) = (1550634391424786855625 : Int) * 2159645160227 * 2159645160227 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) = N3.frac (1550634391424786855625) (4664067218091904502691529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P01LogY ^ 2) = (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) := pow_two q11EdgeS005G028082P01LogY
  have hBridge10 : (q11EdgeS005G028082P01LogY ^ 2) = N3.frac (1550634391424786855625) (4664067218091904502691529) := hBridge9.trans hBridge8
  have hInt11 : (21753523014879557080388752788007621261205328357841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (101459893571707515111472208874862797378174692991685791301951914414151428889 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2404467015869319095534197471461774594140625 : Int) * (1550634391424786855625 : Int) * (101459893571707515111472208874862797378174692991685791301951914414151428889 : Int) = (3728449247853494934413496150335609451124593117461881642822265625 : Int) * 21753523014879557080388752788007621261205328357841 * 4664067218091904502691529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P01LogP2 * (q11EdgeS005G028082P01LogY ^ 2)) = N3.frac (3728449247853494934413496150335609451124593117461881642822265625) (101459893571707515111472208874862797378174692991685791301951914414151428889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101459893571707515111472208874862797378174692991685791301951914414151428889 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (101459893571707515111472208874862797378174692991685791301951914414151428889 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3728449247853494934413496150335609451124593117461881642822265625 : Int) * 101459893571707515111472208874862797378174692991685791301951914414151428889 = (3728449247853494934413496150335609451124593117461881642822265625 : Int) * 101459893571707515111472208874862797378174692991685791301951914414151428889 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P01LogP2 * (q11EdgeS005G028082P01LogY ^ 2)) = q11EdgeS005G028082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P01LogY ^ 2) 2 q11EdgeS005G028082P01LogP2 q11EdgeS005G028082P01LogP3 q11EdgeS005G028082P01LogP2_exact hBridge19
theorem q11EdgeS005G028082P01LogP4_exact : (q11EdgeS005G028082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P01LogP4 := by
  have hBridge1 : q11EdgeS005G028082P01LogP4 = N3.frac (5781461630403508407198938939112876840122533541029544337405932362512488940582275390625) (473215763558894574577500384339022891560326445102129092004359003491314660664469775049535681746181281) := by simp only [q11EdgeS005G028082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P01LogP3 = N3.frac (3728449247853494934413496150335609451124593117461881642822265625) (101459893571707515111472208874862797378174692991685791301951914414151428889) := by simp only [q11EdgeS005G028082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P01LogY = N3.frac (-39378095325) (2159645160227) := by simp only [q11EdgeS005G028082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-39378095325 : Int) * (-39378095325 : Int) * (4664067218091904502691529 : Int) = (1550634391424786855625 : Int) * 2159645160227 * 2159645160227 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) = N3.frac (1550634391424786855625) (4664067218091904502691529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P01LogY ^ 2) = (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) := pow_two q11EdgeS005G028082P01LogY
  have hBridge10 : (q11EdgeS005G028082P01LogY ^ 2) = N3.frac (1550634391424786855625) (4664067218091904502691529) := hBridge9.trans hBridge8
  have hInt11 : (101459893571707515111472208874862797378174692991685791301951914414151428889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (473215763558894574577500384339022891560326445102129092004359003491314660664469775049535681746181281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3728449247853494934413496150335609451124593117461881642822265625 : Int) * (1550634391424786855625 : Int) * (473215763558894574577500384339022891560326445102129092004359003491314660664469775049535681746181281 : Int) = (5781461630403508407198938939112876840122533541029544337405932362512488940582275390625 : Int) * 101459893571707515111472208874862797378174692991685791301951914414151428889 * 4664067218091904502691529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P01LogP3 * (q11EdgeS005G028082P01LogY ^ 2)) = N3.frac (5781461630403508407198938939112876840122533541029544337405932362512488940582275390625) (473215763558894574577500384339022891560326445102129092004359003491314660664469775049535681746181281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (473215763558894574577500384339022891560326445102129092004359003491314660664469775049535681746181281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (473215763558894574577500384339022891560326445102129092004359003491314660664469775049535681746181281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5781461630403508407198938939112876840122533541029544337405932362512488940582275390625 : Int) * 473215763558894574577500384339022891560326445102129092004359003491314660664469775049535681746181281 = (5781461630403508407198938939112876840122533541029544337405932362512488940582275390625 : Int) * 473215763558894574577500384339022891560326445102129092004359003491314660664469775049535681746181281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P01LogP3 * (q11EdgeS005G028082P01LogY ^ 2)) = q11EdgeS005G028082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P01LogY ^ 2) 3 q11EdgeS005G028082P01LogP3 q11EdgeS005G028082P01LogP4 q11EdgeS005G028082P01LogP3_exact hBridge19
theorem q11EdgeS005G028082P01LogP5_exact : (q11EdgeS005G028082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P01LogP5 := by
  have hBridge1 : q11EdgeS005G028082P01LogP5 = N3.frac (8964933236806500250155998933959771245023541442634957859243483513044934595767139587598616204166412353515625) (2207110129899369857020648120283203106168578203276348926093999240882391281437715487699386119098264830629689899494282057068649) := by simp only [q11EdgeS005G028082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P01LogP4 = N3.frac (5781461630403508407198938939112876840122533541029544337405932362512488940582275390625) (473215763558894574577500384339022891560326445102129092004359003491314660664469775049535681746181281) := by simp only [q11EdgeS005G028082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P01LogY = N3.frac (-39378095325) (2159645160227) := by simp only [q11EdgeS005G028082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-39378095325 : Int) * (-39378095325 : Int) * (4664067218091904502691529 : Int) = (1550634391424786855625 : Int) * 2159645160227 * 2159645160227 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) = N3.frac (1550634391424786855625) (4664067218091904502691529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P01LogY ^ 2) = (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) := pow_two q11EdgeS005G028082P01LogY
  have hBridge10 : (q11EdgeS005G028082P01LogY ^ 2) = N3.frac (1550634391424786855625) (4664067218091904502691529) := hBridge9.trans hBridge8
  have hInt11 : (473215763558894574577500384339022891560326445102129092004359003491314660664469775049535681746181281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2207110129899369857020648120283203106168578203276348926093999240882391281437715487699386119098264830629689899494282057068649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5781461630403508407198938939112876840122533541029544337405932362512488940582275390625 : Int) * (1550634391424786855625 : Int) * (2207110129899369857020648120283203106168578203276348926093999240882391281437715487699386119098264830629689899494282057068649 : Int) = (8964933236806500250155998933959771245023541442634957859243483513044934595767139587598616204166412353515625 : Int) * 473215763558894574577500384339022891560326445102129092004359003491314660664469775049535681746181281 * 4664067218091904502691529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P01LogP4 * (q11EdgeS005G028082P01LogY ^ 2)) = N3.frac (8964933236806500250155998933959771245023541442634957859243483513044934595767139587598616204166412353515625) (2207110129899369857020648120283203106168578203276348926093999240882391281437715487699386119098264830629689899494282057068649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2207110129899369857020648120283203106168578203276348926093999240882391281437715487699386119098264830629689899494282057068649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2207110129899369857020648120283203106168578203276348926093999240882391281437715487699386119098264830629689899494282057068649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8964933236806500250155998933959771245023541442634957859243483513044934595767139587598616204166412353515625 : Int) * 2207110129899369857020648120283203106168578203276348926093999240882391281437715487699386119098264830629689899494282057068649 = (8964933236806500250155998933959771245023541442634957859243483513044934595767139587598616204166412353515625 : Int) * 2207110129899369857020648120283203106168578203276348926093999240882391281437715487699386119098264830629689899494282057068649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P01LogP4 * (q11EdgeS005G028082P01LogY ^ 2)) = q11EdgeS005G028082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P01LogY ^ 2) 4 q11EdgeS005G028082P01LogP4 q11EdgeS005G028082P01LogP5 q11EdgeS005G028082P01LogP4_exact hBridge19
theorem q11EdgeS005G028082P01LogP6_exact : (q11EdgeS005G028082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P01LogP6 := by
  have hBridge1 : q11EdgeS005G028082P01LogP6 = N3.frac (13901333793819292100793081819781901805914014222981360913897462841701393415320096108497675050306791904417601208746433258056640625) (10294110003582215947861189604768683690584134833979158689550344978680840671137192127327423283186501877696966459614035697507461847258293142800423774321) := by simp only [q11EdgeS005G028082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P01LogP5 = N3.frac (8964933236806500250155998933959771245023541442634957859243483513044934595767139587598616204166412353515625) (2207110129899369857020648120283203106168578203276348926093999240882391281437715487699386119098264830629689899494282057068649) := by simp only [q11EdgeS005G028082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P01LogY = N3.frac (-39378095325) (2159645160227) := by simp only [q11EdgeS005G028082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-39378095325 : Int) * (-39378095325 : Int) * (4664067218091904502691529 : Int) = (1550634391424786855625 : Int) * 2159645160227 * 2159645160227 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) = N3.frac (1550634391424786855625) (4664067218091904502691529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P01LogY ^ 2) = (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) := pow_two q11EdgeS005G028082P01LogY
  have hBridge10 : (q11EdgeS005G028082P01LogY ^ 2) = N3.frac (1550634391424786855625) (4664067218091904502691529) := hBridge9.trans hBridge8
  have hInt11 : (2207110129899369857020648120283203106168578203276348926093999240882391281437715487699386119098264830629689899494282057068649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10294110003582215947861189604768683690584134833979158689550344978680840671137192127327423283186501877696966459614035697507461847258293142800423774321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8964933236806500250155998933959771245023541442634957859243483513044934595767139587598616204166412353515625 : Int) * (1550634391424786855625 : Int) * (10294110003582215947861189604768683690584134833979158689550344978680840671137192127327423283186501877696966459614035697507461847258293142800423774321 : Int) = (13901333793819292100793081819781901805914014222981360913897462841701393415320096108497675050306791904417601208746433258056640625 : Int) * 2207110129899369857020648120283203106168578203276348926093999240882391281437715487699386119098264830629689899494282057068649 * 4664067218091904502691529 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P01LogP5 * (q11EdgeS005G028082P01LogY ^ 2)) = N3.frac (13901333793819292100793081819781901805914014222981360913897462841701393415320096108497675050306791904417601208746433258056640625) (10294110003582215947861189604768683690584134833979158689550344978680840671137192127327423283186501877696966459614035697507461847258293142800423774321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10294110003582215947861189604768683690584134833979158689550344978680840671137192127327423283186501877696966459614035697507461847258293142800423774321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10294110003582215947861189604768683690584134833979158689550344978680840671137192127327423283186501877696966459614035697507461847258293142800423774321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13901333793819292100793081819781901805914014222981360913897462841701393415320096108497675050306791904417601208746433258056640625 : Int) * 10294110003582215947861189604768683690584134833979158689550344978680840671137192127327423283186501877696966459614035697507461847258293142800423774321 = (13901333793819292100793081819781901805914014222981360913897462841701393415320096108497675050306791904417601208746433258056640625 : Int) * 10294110003582215947861189604768683690584134833979158689550344978680840671137192127327423283186501877696966459614035697507461847258293142800423774321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P01LogP5 * (q11EdgeS005G028082P01LogY ^ 2)) = q11EdgeS005G028082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P01LogY ^ 2) 5 q11EdgeS005G028082P01LogP5 q11EdgeS005G028082P01LogP6 q11EdgeS005G028082P01LogP5_exact hBridge19
def q11EdgeS005G028082P01LogPositive : QI := ⟨((-802223928745 : Rat) / 1099511627776), ((-802223928743 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P01LogPositive_exact : logPos q11EdgeS005G028082P01LogArgument q11EdgeS005G028082P01LogK = q11EdgeS005G028082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G028082P01LogArgument q11EdgeS005G028082P01LogK q11EdgeS005G028082P01LogDown q11EdgeS005G028082P01LogUp q11EdgeS005G028082P01LogY q11EdgeS005G028082P01LogH0 q11EdgeS005G028082P01LogP6 q11EdgeS005G028082P01LogPositive
    q11EdgeS005G028082P01LogDown_exact q11EdgeS005G028082P01LogUp_exact q11EdgeS005G028082P01LogY_exact q11EdgeS005G028082P01LogH0_exact q11EdgeS005G028082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P01LogDown = N3.frac (1060133532451) (1099511627776) := by simp only [q11EdgeS005G028082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P01LogUp = N3.frac (265033383113) (274877906944) := by simp only [q11EdgeS005G028082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P01LogY = N3.frac (-39378095325) (2159645160227) := by simp only [q11EdgeS005G028082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G028082P01LogH0 = N3.frac (169966317565778013871991414901894278040392742945287786931193937973879295859512480705703420166675068738902131008455671705380348) (169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973) := by simp only [q11EdgeS005G028082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P01LogP6 = N3.frac (13901333793819292100793081819781901805914014222981360913897462841701393415320096108497675050306791904417601208746433258056640625) (10294110003582215947861189604768683690584134833979158689550344978680840671137192127327423283186501877696966459614035697507461847258293142800423774321) := by simp only [q11EdgeS005G028082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1060133532451 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G028082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2159645160227 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-39378095325 : Int) * 1 < (0 : Int) * 2159645160227 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G028082P01LogY) = N3.frac (39378095325) (2159645160227) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-39378095325) (2159645160227))
  have hInt18 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (367026252679637273665380260174383149644543183773339837169745246631577458165486644482210274074792412827526045842842227054443229320843595871 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-39378095325 : Int) * (169966317565778013871991414901894278040392742945287786931193937973879295859512480705703420166675068738902131008455671705380348 : Int) * (367026252679637273665380260174383149644543183773339837169745246631577458165486644482210274074792412827526045842842227054443229320843595871 : Int) = (-6692949855144428588040450283588418403746639632137763733334844105597556272399760273256412550501858245101415650696605821451372658925673100 : Int) * 2159645160227 * 169947480002251478990589905261806639174980521652278867309237941547944128670704092552852731170566391958486122261059718394285973 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogH0) = N3.frac (-6692949855144428588040450283588418403746639632137763733334844105597556272399760273256412550501858245101415650696605821451372658925673100) (367026252679637273665380260174383149644543183773339837169745246631577458165486644482210274074792412827526045842842227054443229320843595871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (367026252679637273665380260174383149644543183773339837169745246631577458165486644482210274074792412827526045842842227054443229320843595871 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (367026252679637273665380260174383149644543183773339837169745246631577458165486644482210274074792412827526045842842227054443229320843595871 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-6692949855144428588040450283588418403746639632137763733334844105597556272399760273256412550501858245101415650696605821451372658925673100 : Int) * (367026252679637273665380260174383149644543183773339837169745246631577458165486644482210274074792412827526045842842227054443229320843595871 : Int) = (-13385899710288857176080900567176836807493279264275527466669688211195112544799520546512825101003716490202831301393211642902745317851346200 : Int) * 1 * 367026252679637273665380260174383149644543183773339837169745246631577458165486644482210274074792412827526045842842227054443229320843595871 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogH0)) = N3.frac (-13385899710288857176080900567176836807493279264275527466669688211195112544799520546512825101003716490202831301393211642902745317851346200) (367026252679637273665380260174383149644543183773339837169745246631577458165486644482210274074792412827526045842842227054443229320843595871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10294110003582215947861189604768683690584134833979158689550344978680840671137192127327423283186501877696966459614035697507461847258293142800423774321 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22231624848080678304686393501945490692223455564753092212072614132066309050313139506120916041708363242782501487424999048521600145650225895037756593576976133130867 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (39378095325 : Int) * (13901333793819292100793081819781901805914014222981360913897462841701393415320096108497675050306791904417601208746433258056640625 : Int) * (22231624848080678304686393501945490692223455564753092212072614132066309050313139506120916041708363242782501487424999048521600145650225895037756593576976133130867 : Int) = (547408047277659980169049483999896200023071700825965835765683409056162855093802059948582990671855022107094589005852272589504718780517578125 : Int) * 2159645160227 * 10294110003582215947861189604768683690584134833979158689550344978680840671137192127327423283186501877696966459614035697507461847258293142800423774321 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G028082P01LogY) * q11EdgeS005G028082P01LogP6) = N3.frac (547408047277659980169049483999896200023071700825965835765683409056162855093802059948582990671855022107094589005852272589504718780517578125) (22231624848080678304686393501945490692223455564753092212072614132066309050313139506120916041708363242782501487424999048521600145650225895037756593576976133130867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2159645160227 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-39378095325 : Int) * (-39378095325 : Int) * (4664067218091904502691529 : Int) = (1550634391424786855625 : Int) * 2159645160227 * 2159645160227 := by decide +kernel
  have hBridge37 : (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) = N3.frac (1550634391424786855625) (4664067218091904502691529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G028082P01LogY ^ 2) = (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogY) := pow_two q11EdgeS005G028082P01LogY
  have hBridge39 : (q11EdgeS005G028082P01LogY ^ 2) = N3.frac (1550634391424786855625) (4664067218091904502691529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4664067218091904502691529 - (1550634391424786855625 : Int) * 1) * (4664067218091904502691529 : Int) = (4662516583700479715835904 : Int) * 1 * 4664067218091904502691529 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G028082P01LogY ^ 2)) = N3.frac (4662516583700479715835904) (4664067218091904502691529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (22231624848080678304686393501945490692223455564753092212072614132066309050313139506120916041708363242782501487424999048521600145650225895037756593576976133130867 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4664067218091904502691529 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (22224233633405862598325891851225168735493726360616013468748973214712132602314299437660227045717695201482624448941209886925249225477687857401939059097450674388992 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4662516583700479715835904 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (547408047277659980169049483999896200023071700825965835765683409056162855093802059948582990671855022107094589005852272589504718780517578125 : Int) * 4664067218091904502691529 * (22224233633405862598325891851225168735493726360616013468748973214712132602314299437660227045717695201482624448941209886925249225477687857401939059097450674388992 : Int) = (547408047277659980169049483999896200023071700825965835765683409056162855093802059948582990671855022107094589005852272589504718780517578125 : Int) * 22231624848080678304686393501945490692223455564753092212072614132066309050313139506120916041708363242782501487424999048521600145650225895037756593576976133130867 * (4662516583700479715835904 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G028082P01LogY) * q11EdgeS005G028082P01LogP6) / ((1 : Rat) - (q11EdgeS005G028082P01LogY ^ 2))) = N3.frac (547408047277659980169049483999896200023071700825965835765683409056162855093802059948582990671855022107094589005852272589504718780517578125) (22224233633405862598325891851225168735493726360616013468748973214712132602314299437660227045717695201482624448941209886925249225477687857401939059097450674388992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (22224233633405862598325891851225168735493726360616013468748973214712132602314299437660227045717695201482624448941209886925249225477687857401939059097450674388992 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (11112116816702931299162945925612584367746863180308006734374486607356066301157149718830113522858847600741312224470604943462624612738843928700969529548725337194496 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (547408047277659980169049483999896200023071700825965835765683409056162855093802059948582990671855022107094589005852272589504718780517578125 : Int) * (11112116816702931299162945925612584367746863180308006734374486607356066301157149718830113522858847600741312224470604943462624612738843928700969529548725337194496 : Int) = (547408047277659980169049483999896200023071700825965835765683409056162855093802059948582990671855022107094589005852272589504718780517578125 : Int) * 1 * 22224233633405862598325891851225168735493726360616013468748973214712132602314299437660227045717695201482624448941209886925249225477687857401939059097450674388992 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G028082P01LogY) * q11EdgeS005G028082P01LogP6) / ((1 : Rat) - (q11EdgeS005G028082P01LogY ^ 2)))) = N3.frac (547408047277659980169049483999896200023071700825965835765683409056162855093802059948582990671855022107094589005852272589504718780517578125) (11112116816702931299162945925612584367746863180308006734374486607356066301157149718830113522858847600741312224470604943462624612738843928700969529548725337194496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G028082P01LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G028082P01LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G028082P01LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G028082P01LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((265033383113 : Int) * 1099511627776 - (1060133532451 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G028082P01LogUp - q11EdgeS005G028082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1060133532451 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1060133532451 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1060133532451 : Int) = (1 : Int) * 1099511627776 * (1060133532451 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082P01LogUp - q11EdgeS005G028082P01LogDown) / q11EdgeS005G028082P01LogDown) = N3.frac (1) (1060133532451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (367026252679637273665380260174383149644543183773339837169745246631577458165486644482210274074792412827526045842842227054443229320843595871 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (11112116816702931299162945925612584367746863180308006734374486607356066301157149718830113522858847600741312224470604943462624612738843928700969529548725337194496 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-13385899710288857176080900567176836807493279264275527466669688211195112544799520546512825101003716490202831301393211642902745317851346200 : Int) * 11112116816702931299162945925612584367746863180308006734374486607356066301157149718830113522858847600741312224470604943462624612738843928700969529548725337194496 - (547408047277659980169049483999896200023071700825965835765683409056162855093802059948582990671855022107094589005852272589504718780517578125 : Int) * 367026252679637273665380260174383149644543183773339837169745246631577458165486644482210274074792412827526045842842227054443229320843595871) * (122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456 : Int) = (-4457998527640945966353649931223072690037308925749318501957781955822603066871634393058917941178497856495823275077734010949051454152099773890563581957696028642575 : Int) * 367026252679637273665380260174383149644543183773339837169745246631577458165486644482210274074792412827526045842842227054443229320843595871 * 11112116816702931299162945925612584367746863180308006734374486607356066301157149718830113522858847600741312224470604943462624612738843928700969529548725337194496 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P01LogY) * q11EdgeS005G028082P01LogP6) / ((1 : Rat) - (q11EdgeS005G028082P01LogY ^ 2))))) = N3.frac (-4457998527640945966353649931223072690037308925749318501957781955822603066871634393058917941178497856495823275077734010949051454152099773890563581957696028642575) (122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G028082P01LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (58285372249475595612903788176411832831008670322126423873004604664286007553448031858029960990642225078656403765285803975147662515700952155928928768651952128000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4457998527640945966353649931223072690037308925749318501957781955822603066871634393058917941178497856495823275077734010949051454152099773890563581957696028642575 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456) * (58285372249475595612903788176411832831008670322126423873004604664286007553448031858029960990642225078656403765285803975147662515700952155928928768651952128000000000000000000000 : Int) = (-42526080791804910446635260665051350057174822035173429550074850501856384203559217415266541281418231452418037569512529331077543409584453612329731402531339799709267179682556588379 : Int) * 122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P01LogY) * q11EdgeS005G028082P01LogP6) / ((1 : Rat) - (q11EdgeS005G028082P01LogY ^ 2))))) + ((q11EdgeS005G028082P01LogK : Rat) * L2.hi)) = N3.frac (-42526080791804910446635260665051350057174822035173429550074850501856384203559217415266541281418231452418037569512529331077543409584453612329731402531339799709267179682556588379) (58285372249475595612903788176411832831008670322126423873004604664286007553448031858029960990642225078656403765285803975147662515700952155928928768651952128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (367026252679637273665380260174383149644543183773339837169745246631577458165486644482210274074792412827526045842842227054443229320843595871 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (11112116816702931299162945925612584367746863180308006734374486607356066301157149718830113522858847600741312224470604943462624612738843928700969529548725337194496 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-13385899710288857176080900567176836807493279264275527466669688211195112544799520546512825101003716490202831301393211642902745317851346200 : Int) * 11112116816702931299162945925612584367746863180308006734374486607356066301157149718830113522858847600741312224470604943462624612738843928700969529548725337194496 + (547408047277659980169049483999896200023071700825965835765683409056162855093802059948582990671855022107094589005852272589504718780517578125 : Int) * 367026252679637273665380260174383149644543183773339837169745246631577458165486644482210274074792412827526045842842227054443229320843595871) * (122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456 : Int) = (-4457998527640945966341606954182964170473589837101320785557274378404431818484789358059682358366434211176954449282953200462695373193971023893594478144524641923825 : Int) * 367026252679637273665380260174383149644543183773339837169745246631577458165486644482210274074792412827526045842842227054443229320843595871 * 11112116816702931299162945925612584367746863180308006734374486607356066301157149718830113522858847600741312224470604943462624612738843928700969529548725337194496 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P01LogY) * q11EdgeS005G028082P01LogP6) / ((1 : Rat) - (q11EdgeS005G028082P01LogY ^ 2))))) = N3.frac (-4457998527640945966341606954182964170473589837101320785557274378404431818484789358059682358366434211176954449282953200462695373193971023893594478144524641923825) (122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1060133532451 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-4457998527640945966341606954182964170473589837101320785557274378404431818484789358059682358366434211176954449282953200462695373193971023893594478144524641923825 : Int) * 1060133532451 + (1 : Int) * 122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456) * (122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456 : Int) = (-4457998527525646071335803108292374162530060007820641507903974265776279422786753840348207283149913289142015564083728130347352443209119635081039394412630835491569 : Int) * 122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456 * 1060133532451 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P01LogY) * q11EdgeS005G028082P01LogP6) / ((1 : Rat) - (q11EdgeS005G028082P01LogY ^ 2))))) + ((q11EdgeS005G028082P01LogUp - q11EdgeS005G028082P01LogDown) / q11EdgeS005G028082P01LogDown)) = N3.frac (-4457998527525646071335803108292374162530060007820641507903974265776279422786753840348207283149913289142015564083728130347352443209119635081039394412630835491569) (122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G028082P01LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (58285372249475595612903788176411832831008670322126423873004604664286007553448031858029960990642225078656403765285803975147662515700952155928928768651952128000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-4457998527525646071335803108292374162530060007820641507903974265776279422786753840348207283149913289142015564083728130347352443209119635081039394412630835491569 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456) * (58285372249475595612903788176411832831008670322126423873004604664286007553448031858029960990642225078656403765285803975147662515700952155928928768651952128000000000000000000000 : Int) = (-42526080791749931172295546563300770808842778710173422196244978759116844237851915366873469445260760170288302118889277795561828074972486147316411882398706363331400117674158542501 : Int) * 122233284983732244290792405181738428045215494983388074078119352680916729312728646907131248751447323608154434469176654378088870740127283215710664825035978709139456 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P01LogY) * q11EdgeS005G028082P01LogP6) / ((1 : Rat) - (q11EdgeS005G028082P01LogY ^ 2))))) + ((q11EdgeS005G028082P01LogUp - q11EdgeS005G028082P01LogDown) / q11EdgeS005G028082P01LogDown)) + ((q11EdgeS005G028082P01LogK : Rat) * L2.lo)) = N3.frac (-42526080791749931172295546563300770808842778710173422196244978759116844237851915366873469445260760170288302118889277795561828074972486147316411882398706363331400117674158542501) (58285372249475595612903788176411832831008670322126423873004604664286007553448031858029960990642225078656403765285803975147662515700952155928928768651952128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (58285372249475595612903788176411832831008670322126423873004604664286007553448031858029960990642225078656403765285803975147662515700952155928928768651952128000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-802223928745 : Int) * 58285372249475595612903788176411832831008670322126423873004604664286007553448031858029960990642225078656403765285803975147662515700952155928928768651952128000000000000000000000 ≤ (-42526080791804910446635260665051350057174822035173429550074850501856384203559217415266541281418231452418037569512529331077543409584453612329731402531339799709267179682556588379 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-42526080791804910446635260665051350057174822035173429550074850501856384203559217415266541281418231452418037569512529331077543409584453612329731402531339799709267179682556588379 : Int) * 1099511627776 < ((-802223928745 : Int)+1) * 58285372249475595612903788176411832831008670322126423873004604664286007553448031858029960990642225078656403765285803975147662515700952155928928768651952128000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P01LogY) * q11EdgeS005G028082P01LogP6) / ((1 : Rat) - (q11EdgeS005G028082P01LogY ^ 2))))) + ((q11EdgeS005G028082P01LogK : Rat) * L2.hi))) = N3.frac (-802223928745) 1099511627776 := root129_rdn_cert (-802223928745 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (58285372249475595612903788176411832831008670322126423873004604664286007553448031858029960990642225078656403765285803975147662515700952155928928768651952128000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-802223928743 : Int)-1) * 58285372249475595612903788176411832831008670322126423873004604664286007553448031858029960990642225078656403765285803975147662515700952155928928768651952128000000000000000000000 < (-42526080791749931172295546563300770808842778710173422196244978759116844237851915366873469445260760170288302118889277795561828074972486147316411882398706363331400117674158542501 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-42526080791749931172295546563300770808842778710173422196244978759116844237851915366873469445260760170288302118889277795561828074972486147316411882398706363331400117674158542501 : Int) * 1099511627776 ≤ (-802223928743 : Int) * 58285372249475595612903788176411832831008670322126423873004604664286007553448031858029960990642225078656403765285803975147662515700952155928928768651952128000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P01LogY) * q11EdgeS005G028082P01LogP6) / ((1 : Rat) - (q11EdgeS005G028082P01LogY ^ 2))))) + ((q11EdgeS005G028082P01LogUp - q11EdgeS005G028082P01LogDown) / q11EdgeS005G028082P01LogDown)) + ((q11EdgeS005G028082P01LogK : Rat) * L2.lo))) = N3.frac (-802223928743) 1099511627776 := root129_rup_cert (-802223928743 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G028082P01LogPositive.lo = N3.frac (-802223928745) (1099511627776) := by simp only [q11EdgeS005G028082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G028082P01LogPositive.hi = N3.frac (-802223928743) (1099511627776) := by simp only [q11EdgeS005G028082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-802223928745 : Int) * 1099511627776 = (-802223928745 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P01LogY) * q11EdgeS005G028082P01LogP6) / ((1 : Rat) - (q11EdgeS005G028082P01LogY ^ 2))))) + ((q11EdgeS005G028082P01LogK : Rat) * L2.hi))) = q11EdgeS005G028082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-802223928743 : Int) * 1099511627776 = (-802223928743 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G028082P01LogY * q11EdgeS005G028082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P01LogY) * q11EdgeS005G028082P01LogP6) / ((1 : Rat) - (q11EdgeS005G028082P01LogY ^ 2))))) + ((q11EdgeS005G028082P01LogUp - q11EdgeS005G028082P01LogDown) / q11EdgeS005G028082P01LogDown)) + ((q11EdgeS005G028082P01LogK : Rat) * L2.lo))) = q11EdgeS005G028082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G028082P01LogValue : QI := ⟨((-802223928745 : Rat) / 1099511627776), ((-802223928743 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P01LogValue_exact : logI q11EdgeS005G028082P01LogArgument = q11EdgeS005G028082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G028082P01LogArgument q11EdgeS005G028082P01LogK q11EdgeS005G028082P01LogPositive q11EdgeS005G028082P01LogValue q11EdgeS005G028082P01LogK_exact q11EdgeS005G028082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P01LogArgument = N3.frac (31294439350002635676362374652599453518972449) (64913709257918715795069575470177587006250000) := by simp only [q11EdgeS005G028082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (64913709257918715795069575470177587006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 64913709257918715795069575470177587006250000 < (31294439350002635676362374652599453518972449 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G028082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P01LogPositive.lo = N3.frac (-802223928745) (1099511627776) := by simp only [q11EdgeS005G028082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G028082P01LogPositive.hi = N3.frac (-802223928743) (1099511627776) := by simp only [q11EdgeS005G028082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G028082P01LogValue.lo = N3.frac (-802223928745) (1099511627776) := by simp only [q11EdgeS005G028082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G028082P01LogValue.hi = N3.frac (-802223928743) (1099511627776) := by simp only [q11EdgeS005G028082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-802223928745 : Int) * 1099511627776 = (-802223928745 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082P01LogPositive.lo = q11EdgeS005G028082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-802223928743 : Int) * 1099511627776 = (-802223928743 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G028082P01LogPositive.hi = q11EdgeS005G028082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G028082P01AtanMagnitude : Rat := ((376230173604705516199 : Rat) / 705062326337500000000)
def q11EdgeS005G028082P01AtanReduced : Rat := ((376230173604705516199 : Rat) / 705062326337500000000)
def q11EdgeS005G028082P01AtanRatio : Rat := ((47398020871911032398 : Rat) / 1786354826279705516199)
def q11EdgeS005G028082P01AtanDown : Rat := ((29173753341 : Rat) / 1099511627776)
def q11EdgeS005G028082P01AtanUp : Rat := ((14586876671 : Rat) / 549755813888)
def q11EdgeS005G028082P01AtanIndex : Nat := 2
theorem q11EdgeS005G028082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G028082P01AtanArgument = q11EdgeS005G028082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G028082P01AtanArgument = N3.frac (-376230173604705516199) (705062326337500000000) := by simp only [q11EdgeS005G028082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (705062326337500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-376230173604705516199 : Int) * 1 < (0 : Int) * 705062326337500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082P01AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G028082P01AtanArgument) = N3.frac (376230173604705516199) (705062326337500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-376230173604705516199) (705062326337500000000))
  have hBridge8 : q11EdgeS005G028082P01AtanMagnitude = N3.frac (376230173604705516199) (705062326337500000000) := by simp only [q11EdgeS005G028082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (705062326337500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (705062326337500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (376230173604705516199 : Int) * 705062326337500000000 = (376230173604705516199 : Int) * 705062326337500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G028082P01AtanArgument) = q11EdgeS005G028082P01AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G028082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082P01AtanMagnitude = q11EdgeS005G028082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G028082P01AtanMagnitude = N3.frac (376230173604705516199) (705062326337500000000) := by simp only [q11EdgeS005G028082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (705062326337500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (376230173604705516199 : Int) * 1 ≤ (1 : Int) * 705062326337500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G028082P01AtanReduced = N3.frac (376230173604705516199) (705062326337500000000) := by simp only [q11EdgeS005G028082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (705062326337500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (705062326337500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (376230173604705516199 : Int) * 705062326337500000000 = (376230173604705516199 : Int) * 705062326337500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082P01AtanMagnitude = q11EdgeS005G028082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G028082P01AtanIndex_exact : atIdx q11EdgeS005G028082P01AtanReduced = q11EdgeS005G028082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G028082P01AtanReduced = N3.frac (376230173604705516199) (705062326337500000000) := by simp only [q11EdgeS005G028082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (705062326337500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 705062326337500000000 ≤ (376230173604705516199 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (705062326337500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 705062326337500000000 ≤ (376230173604705516199 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (705062326337500000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (376230173604705516199 : Int) * 8 < (5 : Int) * 705062326337500000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G028082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G028082P01AtanIndex]
theorem q11EdgeS005G028082P01AtanRatio_exact : (q11EdgeS005G028082P01AtanReduced - (q11EdgeS005G028082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082P01AtanReduced * ((q11EdgeS005G028082P01AtanIndex : Rat) / 4)) = q11EdgeS005G028082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G028082P01AtanReduced = N3.frac (376230173604705516199) (705062326337500000000) := by simp only [q11EdgeS005G028082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G028082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G028082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G028082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G028082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (705062326337500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (705062326337500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((376230173604705516199 : Int) * 2 - (1 : Int) * 705062326337500000000) * (705062326337500000000 : Int) = (23699010435955516199 : Int) * 705062326337500000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082P01AtanReduced - ((q11EdgeS005G028082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (23699010435955516199) (705062326337500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (705062326337500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (376230173604705516199 : Int) * (1 : Int) * (1410124652675000000000 : Int) = (376230173604705516199 : Int) * 705062326337500000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P01AtanReduced * ((q11EdgeS005G028082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (376230173604705516199) (1410124652675000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1410124652675000000000 + (376230173604705516199 : Int) * 1) * (1410124652675000000000 : Int) = (1786354826279705516199 : Int) * 1 * 1410124652675000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G028082P01AtanReduced * ((q11EdgeS005G028082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1786354826279705516199) (1410124652675000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (705062326337500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1786354826279705516199 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1786354826279705516199 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (23699010435955516199 : Int) * 1410124652675000000000 * (1786354826279705516199 : Int) = (47398020871911032398 : Int) * 705062326337500000000 * (1786354826279705516199 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G028082P01AtanReduced - ((q11EdgeS005G028082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P01AtanReduced * ((q11EdgeS005G028082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (47398020871911032398) (1786354826279705516199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G028082P01AtanRatio = N3.frac (47398020871911032398) (1786354826279705516199) := by simp only [q11EdgeS005G028082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1786354826279705516199 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1786354826279705516199 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (47398020871911032398 : Int) * 1786354826279705516199 = (47398020871911032398 : Int) * 1786354826279705516199 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082P01AtanReduced - ((q11EdgeS005G028082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P01AtanReduced * ((q11EdgeS005G028082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082P01AtanDown_exact : rdn q11EdgeS005G028082P01AtanRatio = q11EdgeS005G028082P01AtanDown := by
  have hBridge1 : q11EdgeS005G028082P01AtanRatio = N3.frac (47398020871911032398) (1786354826279705516199) := by simp only [q11EdgeS005G028082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1786354826279705516199 : Nat) := by decide +kernel
  have hInt3 : (29173753341 : Int) * 1786354826279705516199 ≤ (47398020871911032398 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (47398020871911032398 : Int) * 1099511627776 < ((29173753341 : Int)+1) * 1786354826279705516199 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G028082P01AtanRatio) = N3.frac (29173753341) 1099511627776 := root129_rdn_cert (29173753341 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P01AtanDown = N3.frac (29173753341) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (29173753341 : Int) * 1099511627776 = (29173753341 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G028082P01AtanRatio) = q11EdgeS005G028082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G028082P01AtanUp_exact : rup q11EdgeS005G028082P01AtanRatio = q11EdgeS005G028082P01AtanUp := by
  have hBridge1 : q11EdgeS005G028082P01AtanRatio = N3.frac (47398020871911032398) (1786354826279705516199) := by simp only [q11EdgeS005G028082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1786354826279705516199 : Nat) := by decide +kernel
  have hInt3 : ((29173753342 : Int)-1) * 1786354826279705516199 < (47398020871911032398 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (47398020871911032398 : Int) * 1099511627776 ≤ (29173753342 : Int) * 1786354826279705516199 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G028082P01AtanRatio) = N3.frac (29173753342) 1099511627776 := root129_rup_cert (29173753342 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P01AtanUp = N3.frac (14586876671) (549755813888) := by simp only [q11EdgeS005G028082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (29173753342 : Int) * 549755813888 = (14586876671 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G028082P01AtanRatio) = q11EdgeS005G028082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G028082P01AtanH0 : Rat := ((993932997287292411747781970933371479264860334413718928230679748475673350133196807759728354057114640649889119242201575838437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G028082P01AtanH1 : Rat := ((822007810822894077505519828433743175024720951780739995624114504400815564827198803280064977165546249 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G028082P01AtanH2 : Rat := ((135978847171893419679293420087553529630420933173635642842672008266442760277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G028082P01AtanH3 : Rat := ((16067720045242230373844791412795660923888915171895 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G028082P01AtanH4 : Rat := ((13290524044804907343807407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G028082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P01AtanP1 : Rat := ((851107884001508662281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G028082P01AtanP2 : Rat := ((724384630209525524723307322869878112122961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G028082P01AtanP3 : Rat := ((616529469820844597759777025335543554066472958303351400094734041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G028082P01AtanP4 : Rat := ((524733092483791039448398600417351656988449510813438412161965241191490709074383407521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G028082P01AtanP5 : Rat := ((446604472009447340907309840134875267677635924892072009569127237872384584828176730110850462234259184415401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G028082P01AtanP6 : Rat := ((380108587157571729650493691648454570350037932426259364227142853189102719353195781657341137451342403796561963938989338524189681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G028082P01AtanH6_exact : hsum (-q11EdgeS005G028082P01AtanDown ^ 2) 6 0 = q11EdgeS005G028082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G028082P01AtanDown = N3.frac (29173753341) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29173753341 : Int) * (29173753341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (851107884001508662281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P01AtanDown ^ 2) = (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) := pow_two q11EdgeS005G028082P01AtanDown
  have hBridge8 : (q11EdgeS005G028082P01AtanDown ^ 2) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P01AtanDown ^ 2)) = N3.frac (-851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G028082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G028082P01AtanH5_exact : hsum (-q11EdgeS005G028082P01AtanDown ^ 2) 5 1 = q11EdgeS005G028082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G028082P01AtanDown = N3.frac (29173753341) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29173753341 : Int) * (29173753341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (851107884001508662281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P01AtanDown ^ 2) = (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) := pow_two q11EdgeS005G028082P01AtanDown
  have hBridge8 : (q11EdgeS005G028082P01AtanDown ^ 2) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P01AtanDown ^ 2)) = N3.frac (-851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-851107884001508662281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH6)) = q11EdgeS005G028082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P01AtanDown ^ 2) 5 0 q11EdgeS005G028082P01AtanH6 q11EdgeS005G028082P01AtanH5 q11EdgeS005G028082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_14bc88a2b0a7ca97 : q11EdgeS005G028082P01AtanH4 = N3.frac (13290524044804907343807407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P01AtanH4_exact : hsum (-q11EdgeS005G028082P01AtanDown ^ 2) 4 2 = q11EdgeS005G028082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G028082P01AtanDown = N3.frac (29173753341) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29173753341 : Int) * (29173753341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (851107884001508662281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P01AtanDown ^ 2) = (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) := pow_two q11EdgeS005G028082P01AtanDown
  have hBridge8 : (q11EdgeS005G028082P01AtanDown ^ 2) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P01AtanDown ^ 2)) = N3.frac (-851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P01AtanH4 = N3.frac (13290524044804907343807407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14bc88a2b0a7ca97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-851107884001508662281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-851107884001508662281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH5) = N3.frac (-851107884001508662281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-851107884001508662281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290524044804907343807407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH5)) = N3.frac (13290524044804907343807407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290524044804907343807407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290524044804907343807407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH5)) = q11EdgeS005G028082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P01AtanDown ^ 2) 4 1 q11EdgeS005G028082P01AtanH5 q11EdgeS005G028082P01AtanH4 q11EdgeS005G028082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0959c023242bfd06 : q11EdgeS005G028082P01AtanH3 = N3.frac (16067720045242230373844791412795660923888915171895) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P01AtanH3_exact : hsum (-q11EdgeS005G028082P01AtanDown ^ 2) 3 3 = q11EdgeS005G028082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G028082P01AtanDown = N3.frac (29173753341) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29173753341 : Int) * (29173753341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (851107884001508662281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P01AtanDown ^ 2) = (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) := pow_two q11EdgeS005G028082P01AtanDown
  have hBridge8 : (q11EdgeS005G028082P01AtanDown ^ 2) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P01AtanDown ^ 2)) = N3.frac (-851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P01AtanH3 = N3.frac (16067720045242230373844791412795660923888915171895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0959c023242bfd06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P01AtanH4 = N3.frac (13290524044804907343807407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_14bc88a2b0a7ca97
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-851107884001508662281 : Int) * (13290524044804907343807407 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1256852199671675199391678154778898903763257263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH4) = N3.frac (-1256852199671675199391678154778898903763257263) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1256852199671675199391678154778898903763257263 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16067720045242230373844791412795660923888915171895 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH4)) = N3.frac (16067720045242230373844791412795660923888915171895) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16067720045242230373844791412795660923888915171895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16067720045242230373844791412795660923888915171895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH4)) = q11EdgeS005G028082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P01AtanDown ^ 2) 3 2 q11EdgeS005G028082P01AtanH4 q11EdgeS005G028082P01AtanH3 q11EdgeS005G028082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d8cbe7c0328d5d4d : q11EdgeS005G028082P01AtanH2 = N3.frac (135978847171893419679293420087553529630420933173635642842672008266442760277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P01AtanH2_exact : hsum (-q11EdgeS005G028082P01AtanDown ^ 2) 2 4 = q11EdgeS005G028082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G028082P01AtanDown = N3.frac (29173753341) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29173753341 : Int) * (29173753341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (851107884001508662281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P01AtanDown ^ 2) = (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) := pow_two q11EdgeS005G028082P01AtanDown
  have hBridge8 : (q11EdgeS005G028082P01AtanDown ^ 2) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P01AtanDown ^ 2)) = N3.frac (-851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P01AtanH2 = N3.frac (135978847171893419679293420087553529630420933173635642842672008266442760277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d8cbe7c0328d5d4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P01AtanH3 = N3.frac (16067720045242230373844791412795660923888915171895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0959c023242bfd06
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-851107884001508662281 : Int) * (16067720045242230373844791412795660923888915171895 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-13675363208434739724097493930239217659065377157403386538333846617792495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH3) = N3.frac (-13675363208434739724097493930239217659065377157403386538333846617792495) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-13675363208434739724097493930239217659065377157403386538333846617792495 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135978847171893419679293420087553529630420933173635642842672008266442760277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH3)) = N3.frac (135978847171893419679293420087553529630420933173635642842672008266442760277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135978847171893419679293420087553529630420933173635642842672008266442760277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135978847171893419679293420087553529630420933173635642842672008266442760277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH3)) = q11EdgeS005G028082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P01AtanDown ^ 2) 2 3 q11EdgeS005G028082P01AtanH3 q11EdgeS005G028082P01AtanH2 q11EdgeS005G028082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0573e56b83071f6b : q11EdgeS005G028082P01AtanH1 = N3.frac (822007810822894077505519828433743175024720951780739995624114504400815564827198803280064977165546249) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P01AtanH1_exact : hsum (-q11EdgeS005G028082P01AtanDown ^ 2) 1 5 = q11EdgeS005G028082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G028082P01AtanDown = N3.frac (29173753341) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29173753341 : Int) * (29173753341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (851107884001508662281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P01AtanDown ^ 2) = (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) := pow_two q11EdgeS005G028082P01AtanDown
  have hBridge8 : (q11EdgeS005G028082P01AtanDown ^ 2) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P01AtanDown ^ 2)) = N3.frac (-851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P01AtanH1 = N3.frac (822007810822894077505519828433743175024720951780739995624114504400815564827198803280064977165546249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0573e56b83071f6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P01AtanH2 = N3.frac (135978847171893419679293420087553529630420933173635642842672008266442760277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d8cbe7c0328d5d4d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-851107884001508662281 : Int) * (135978847171893419679293420087553529630420933173635642842672008266442760277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-115732668885434738854509480511463032440096442190440268498838203579676532782602826258475435011837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH2) = N3.frac (-115732668885434738854509480511463032440096442190440268498838203579676532782602826258475435011837) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-115732668885434738854509480511463032440096442190440268498838203579676532782602826258475435011837 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822007810822894077505519828433743175024720951780739995624114504400815564827198803280064977165546249 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH2)) = N3.frac (822007810822894077505519828433743175024720951780739995624114504400815564827198803280064977165546249) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822007810822894077505519828433743175024720951780739995624114504400815564827198803280064977165546249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822007810822894077505519828433743175024720951780739995624114504400815564827198803280064977165546249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH2)) = q11EdgeS005G028082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P01AtanDown ^ 2) 1 4 q11EdgeS005G028082P01AtanH2 q11EdgeS005G028082P01AtanH1 q11EdgeS005G028082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8bee3d37bcac2576 : q11EdgeS005G028082P01AtanH0 = N3.frac (993932997287292411747781970933371479264860334413718928230679748475673350133196807759728354057114640649889119242201575838437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P01AtanH0_exact : hsum (-q11EdgeS005G028082P01AtanDown ^ 2) 0 6 = q11EdgeS005G028082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G028082P01AtanDown = N3.frac (29173753341) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29173753341 : Int) * (29173753341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (851107884001508662281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P01AtanDown ^ 2) = (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) := pow_two q11EdgeS005G028082P01AtanDown
  have hBridge8 : (q11EdgeS005G028082P01AtanDown ^ 2) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P01AtanDown ^ 2)) = N3.frac (-851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P01AtanH0 = N3.frac (993932997287292411747781970933371479264860334413718928230679748475673350133196807759728354057114640649889119242201575838437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8bee3d37bcac2576
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P01AtanH1 = N3.frac (822007810822894077505519828433743175024720951780739995624114504400815564827198803280064977165546249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0573e56b83071f6b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-851107884001508662281 : Int) * (822007810822894077505519828433743175024720951780739995624114504400815564827198803280064977165546249 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-233205776167395269746910287788092352076395825532124209124103792475984343287052172685106955738424452933601967306209111323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH1) = N3.frac (-233205776167395269746910287788092352076395825532124209124103792475984343287052172685106955738424452933601967306209111323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-233205776167395269746910287788092352076395825532124209124103792475984343287052172685106955738424452933601967306209111323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993932997287292411747781970933371479264860334413718928230679748475673350133196807759728354057114640649889119242201575838437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH1)) = N3.frac (993932997287292411747781970933371479264860334413718928230679748475673350133196807759728354057114640649889119242201575838437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993932997287292411747781970933371479264860334413718928230679748475673350133196807759728354057114640649889119242201575838437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993932997287292411747781970933371479264860334413718928230679748475673350133196807759728354057114640649889119242201575838437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P01AtanDown ^ 2)) * q11EdgeS005G028082P01AtanH1)) = q11EdgeS005G028082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P01AtanDown ^ 2) 0 5 q11EdgeS005G028082P01AtanH1 q11EdgeS005G028082P01AtanH0 q11EdgeS005G028082P01AtanH1_exact hBridge33
theorem q11EdgeS005G028082P01AtanP0_exact : (q11EdgeS005G028082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G028082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2b7bb6ef9b8e5af1 : q11EdgeS005G028082P01AtanP1 = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P01AtanP1_exact : (q11EdgeS005G028082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G028082P01AtanP1 = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b7bb6ef9b8e5af1
  have hBridge2 : q11EdgeS005G028082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P01AtanDown = N3.frac (29173753341) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29173753341 : Int) * (29173753341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (851107884001508662281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P01AtanDown ^ 2) = (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) := pow_two q11EdgeS005G028082P01AtanDown
  have hBridge10 : (q11EdgeS005G028082P01AtanDown ^ 2) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (851107884001508662281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (851107884001508662281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P01AtanP0 * (q11EdgeS005G028082P01AtanDown ^ 2)) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (851107884001508662281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (851107884001508662281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P01AtanP0 * (q11EdgeS005G028082P01AtanDown ^ 2)) = q11EdgeS005G028082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P01AtanDown ^ 2) 0 q11EdgeS005G028082P01AtanP0 q11EdgeS005G028082P01AtanP1 q11EdgeS005G028082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_71417e9fa278400c : q11EdgeS005G028082P01AtanP2 = N3.frac (724384630209525524723307322869878112122961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P01AtanP2_exact : (q11EdgeS005G028082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G028082P01AtanP2 = N3.frac (724384630209525524723307322869878112122961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71417e9fa278400c
  have hBridge2 : q11EdgeS005G028082P01AtanP1 = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b7bb6ef9b8e5af1
  have hBridge3 : q11EdgeS005G028082P01AtanDown = N3.frac (29173753341) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29173753341 : Int) * (29173753341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (851107884001508662281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P01AtanDown ^ 2) = (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) := pow_two q11EdgeS005G028082P01AtanDown
  have hBridge10 : (q11EdgeS005G028082P01AtanDown ^ 2) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (851107884001508662281 : Int) * (851107884001508662281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (724384630209525524723307322869878112122961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P01AtanP1 * (q11EdgeS005G028082P01AtanDown ^ 2)) = N3.frac (724384630209525524723307322869878112122961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (724384630209525524723307322869878112122961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (724384630209525524723307322869878112122961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P01AtanP1 * (q11EdgeS005G028082P01AtanDown ^ 2)) = q11EdgeS005G028082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P01AtanDown ^ 2) 1 q11EdgeS005G028082P01AtanP1 q11EdgeS005G028082P01AtanP2 q11EdgeS005G028082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a29a09251372df67 : q11EdgeS005G028082P01AtanP3 = N3.frac (616529469820844597759777025335543554066472958303351400094734041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P01AtanP3_exact : (q11EdgeS005G028082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G028082P01AtanP3 = N3.frac (616529469820844597759777025335543554066472958303351400094734041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a29a09251372df67
  have hBridge2 : q11EdgeS005G028082P01AtanP2 = N3.frac (724384630209525524723307322869878112122961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71417e9fa278400c
  have hBridge3 : q11EdgeS005G028082P01AtanDown = N3.frac (29173753341) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29173753341 : Int) * (29173753341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (851107884001508662281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P01AtanDown ^ 2) = (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) := pow_two q11EdgeS005G028082P01AtanDown
  have hBridge10 : (q11EdgeS005G028082P01AtanDown ^ 2) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (724384630209525524723307322869878112122961 : Int) * (851107884001508662281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (616529469820844597759777025335543554066472958303351400094734041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P01AtanP2 * (q11EdgeS005G028082P01AtanDown ^ 2)) = N3.frac (616529469820844597759777025335543554066472958303351400094734041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (616529469820844597759777025335543554066472958303351400094734041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (616529469820844597759777025335543554066472958303351400094734041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P01AtanP2 * (q11EdgeS005G028082P01AtanDown ^ 2)) = q11EdgeS005G028082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P01AtanDown ^ 2) 2 q11EdgeS005G028082P01AtanP2 q11EdgeS005G028082P01AtanP3 q11EdgeS005G028082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e2dd919ffaef183d : q11EdgeS005G028082P01AtanP4 = N3.frac (524733092483791039448398600417351656988449510813438412161965241191490709074383407521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P01AtanP4_exact : (q11EdgeS005G028082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G028082P01AtanP4 = N3.frac (524733092483791039448398600417351656988449510813438412161965241191490709074383407521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e2dd919ffaef183d
  have hBridge2 : q11EdgeS005G028082P01AtanP3 = N3.frac (616529469820844597759777025335543554066472958303351400094734041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a29a09251372df67
  have hBridge3 : q11EdgeS005G028082P01AtanDown = N3.frac (29173753341) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29173753341 : Int) * (29173753341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (851107884001508662281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P01AtanDown ^ 2) = (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) := pow_two q11EdgeS005G028082P01AtanDown
  have hBridge10 : (q11EdgeS005G028082P01AtanDown ^ 2) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (616529469820844597759777025335543554066472958303351400094734041 : Int) * (851107884001508662281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (524733092483791039448398600417351656988449510813438412161965241191490709074383407521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P01AtanP3 * (q11EdgeS005G028082P01AtanDown ^ 2)) = N3.frac (524733092483791039448398600417351656988449510813438412161965241191490709074383407521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (524733092483791039448398600417351656988449510813438412161965241191490709074383407521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (524733092483791039448398600417351656988449510813438412161965241191490709074383407521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P01AtanP3 * (q11EdgeS005G028082P01AtanDown ^ 2)) = q11EdgeS005G028082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P01AtanDown ^ 2) 3 q11EdgeS005G028082P01AtanP3 q11EdgeS005G028082P01AtanP4 q11EdgeS005G028082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8bf0ce6e9adcb33f : q11EdgeS005G028082P01AtanP5 = N3.frac (446604472009447340907309840134875267677635924892072009569127237872384584828176730110850462234259184415401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P01AtanP5_exact : (q11EdgeS005G028082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G028082P01AtanP5 = N3.frac (446604472009447340907309840134875267677635924892072009569127237872384584828176730110850462234259184415401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8bf0ce6e9adcb33f
  have hBridge2 : q11EdgeS005G028082P01AtanP4 = N3.frac (524733092483791039448398600417351656988449510813438412161965241191490709074383407521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e2dd919ffaef183d
  have hBridge3 : q11EdgeS005G028082P01AtanDown = N3.frac (29173753341) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29173753341 : Int) * (29173753341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (851107884001508662281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P01AtanDown ^ 2) = (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) := pow_two q11EdgeS005G028082P01AtanDown
  have hBridge10 : (q11EdgeS005G028082P01AtanDown ^ 2) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (524733092483791039448398600417351656988449510813438412161965241191490709074383407521 : Int) * (851107884001508662281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (446604472009447340907309840134875267677635924892072009569127237872384584828176730110850462234259184415401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P01AtanP4 * (q11EdgeS005G028082P01AtanDown ^ 2)) = N3.frac (446604472009447340907309840134875267677635924892072009569127237872384584828176730110850462234259184415401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (446604472009447340907309840134875267677635924892072009569127237872384584828176730110850462234259184415401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (446604472009447340907309840134875267677635924892072009569127237872384584828176730110850462234259184415401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P01AtanP4 * (q11EdgeS005G028082P01AtanDown ^ 2)) = q11EdgeS005G028082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P01AtanDown ^ 2) 4 q11EdgeS005G028082P01AtanP4 q11EdgeS005G028082P01AtanP5 q11EdgeS005G028082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_40679ae5f7af6e4f : q11EdgeS005G028082P01AtanP6 = N3.frac (380108587157571729650493691648454570350037932426259364227142853189102719353195781657341137451342403796561963938989338524189681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P01AtanP6_exact : (q11EdgeS005G028082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G028082P01AtanP6 = N3.frac (380108587157571729650493691648454570350037932426259364227142853189102719353195781657341137451342403796561963938989338524189681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_40679ae5f7af6e4f
  have hBridge2 : q11EdgeS005G028082P01AtanP5 = N3.frac (446604472009447340907309840134875267677635924892072009569127237872384584828176730110850462234259184415401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8bf0ce6e9adcb33f
  have hBridge3 : q11EdgeS005G028082P01AtanDown = N3.frac (29173753341) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29173753341 : Int) * (29173753341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (851107884001508662281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P01AtanDown ^ 2) = (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanDown) := pow_two q11EdgeS005G028082P01AtanDown
  have hBridge10 : (q11EdgeS005G028082P01AtanDown ^ 2) = N3.frac (851107884001508662281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (446604472009447340907309840134875267677635924892072009569127237872384584828176730110850462234259184415401 : Int) * (851107884001508662281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (380108587157571729650493691648454570350037932426259364227142853189102719353195781657341137451342403796561963938989338524189681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P01AtanP5 * (q11EdgeS005G028082P01AtanDown ^ 2)) = N3.frac (380108587157571729650493691648454570350037932426259364227142853189102719353195781657341137451342403796561963938989338524189681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (380108587157571729650493691648454570350037932426259364227142853189102719353195781657341137451342403796561963938989338524189681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (380108587157571729650493691648454570350037932426259364227142853189102719353195781657341137451342403796561963938989338524189681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P01AtanP5 * (q11EdgeS005G028082P01AtanDown ^ 2)) = q11EdgeS005G028082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P01AtanDown ^ 2) 5 q11EdgeS005G028082P01AtanP5 q11EdgeS005G028082P01AtanP6 q11EdgeS005G028082P01AtanP5_exact hBridge19
def q11EdgeS005G028082P01AtanSeries : QI := ⟨((455714052752002000670347865935208431232113431057380816123269494633092268928190793718976817607180836613447516223774660034714017161000435018097860955939963273811 : Rat) / (5005 * 2 ^ 520)), ((455714052767626352173218086559962193782058672523904514323119502019502283110821470687774335167795278870778074684370931146801746232021683172271462034749380754861 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G028082P01AtanShifted : QI := ⟨((803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107 : Rat) / (477313995361328125 * 2 ^ 520)), ((160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G028082P01AtanPositive : QI := ⟨((803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107 : Rat) / (477313995361328125 * 2 ^ 520)), ((160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G028082P01AtanValue : QI := ⟨((-538952847219 : Rat) / 1099511627776), ((-538952847217 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a6aae309b274632c : q11EdgeS005G028082P01AtanSeries.lo = N3.frac (455714052752002000670347865935208431232113431057380816123269494633092268928190793718976817607180836613447516223774660034714017161000435018097860955939963273811) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_77cc9c04e325b305 : q11EdgeS005G028082P01AtanSeries.hi = N3.frac (455714052767626352173218086559962193782058672523904514323119502019502283110821470687774335167795278870778074684370931146801746232021683172271462034749380754861) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P01AtanSeries_exact : atser q11EdgeS005G028082P01AtanRatio = q11EdgeS005G028082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G028082P01AtanRatio q11EdgeS005G028082P01AtanDown q11EdgeS005G028082P01AtanUp q11EdgeS005G028082P01AtanH0 q11EdgeS005G028082P01AtanP6 q11EdgeS005G028082P01AtanSeries
    q11EdgeS005G028082P01AtanDown_exact q11EdgeS005G028082P01AtanUp_exact q11EdgeS005G028082P01AtanH0_exact q11EdgeS005G028082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P01AtanDown = N3.frac (29173753341) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P01AtanUp = N3.frac (14586876671) (549755813888) := by simp only [q11EdgeS005G028082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P01AtanH0 = N3.frac (993932997287292411747781970933371479264860334413718928230679748475673350133196807759728354057114640649889119242201575838437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8bee3d37bcac2576
  have hBridge7 : q11EdgeS005G028082P01AtanP6 = N3.frac (380108587157571729650493691648454570350037932426259364227142853189102719353195781657341137451342403796561963938989338524189681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_40679ae5f7af6e4f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (29173753341 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G028082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (29173753341 : Int) * (993932997287292411747781970933371479264860334413718928230679748475673350133196807759728354057114640649889119242201575838437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (28996756100340290934070801923857011081597331405000609858704732530793215055673013165390909794426179152479717103771725611312066304968017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanH0) = N3.frac (28996756100340290934070801923857011081597331405000609858704732530793215055673013165390909794426179152479717103771725611312066304968017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29173753341 : Int) * (380108587157571729650493691648454570350037932426259364227142853189102719353195781657341137451342403796561963938989338524189681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11089194164530997941338239099028525319236138670597316363254144696109857963522480794152962525897840677694920679778611734933458715391474221 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanP6) = N3.frac (11089194164530997941338239099028525319236138670597316363254144696109857963522480794152962525897840677694920679778611734933458715391474221) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11089194164530997941338239099028525319236138670597316363254144696109857963522480794152962525897840677694920679778611734933458715391474221 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11089194164530997941338239099028525319236138670597316363254144696109857963522480794152962525897840677694920679778611734933458715391474221 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanP6) / (13 : Rat)) = N3.frac (11089194164530997941338239099028525319236138670597316363254144696109857963522480794152962525897840677694920679778611734933458715391474221) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((28996756100340290934070801923857011081597331405000609858704732530793215055673013165390909794426179152479717103771725611312066304968017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11089194164530997941338239099028525319236138670597316363254144696109857963522480794152962525897840677694920679778611734933458715391474221 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (455714052752002000670347865935208431232113431057380816123269494633092268928190793718976817607180836613447516223774660034714017161000435018097860955939963273811 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanH0) - ((q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanP6) / (13 : Rat))) = N3.frac (455714052752002000670347865935208431232113431057380816123269494633092268928190793718976817607180836613447516223774660034714017161000435018097860955939963273811) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((28996756100340290934070801923857011081597331405000609858704732530793215055673013165390909794426179152479717103771725611312066304968017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11089194164530997941338239099028525319236138670597316363254144696109857963522480794152962525897840677694920679778611734933458715391474221 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (455714052752002000678886545441897299646943875163632780619081321409452202527896485134981408239093146824945297368715997356539106084429966053996624166791398423981 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanH0) + ((q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanP6) / (13 : Rat))) = N3.frac (455714052752002000678886545441897299646943875163632780619081321409452202527896485134981408239093146824945297368715997356539106084429966053996624166791398423981) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((14586876671 : Int) * 1099511627776 - (29173753341 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G028082P01AtanUp - q11EdgeS005G028082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((455714052752002000678886545441897299646943875163632780619081321409452202527896485134981408239093146824945297368715997356539106084429966053996624166791398423981 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (455714052767626352173218086559962193782058672523904514323119502019502283110821470687774335167795278870778074684370931146801746232021683172271462034749380754861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanH0) + ((q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P01AtanUp - q11EdgeS005G028082P01AtanDown)) = N3.frac (455714052767626352173218086559962193782058672523904514323119502019502283110821470687774335167795278870778074684370931146801746232021683172271462034749380754861) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G028082P01AtanSeries.lo = N3.frac (455714052752002000670347865935208431232113431057380816123269494633092268928190793718976817607180836613447516223774660034714017161000435018097860955939963273811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6aae309b274632c
  have hBridge52 : q11EdgeS005G028082P01AtanSeries.hi = N3.frac (455714052767626352173218086559962193782058672523904514323119502019502283110821470687774335167795278870778074684370931146801746232021683172271462034749380754861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77cc9c04e325b305
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (455714052752002000670347865935208431232113431057380816123269494633092268928190793718976817607180836613447516223774660034714017161000435018097860955939963273811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (455714052752002000670347865935208431232113431057380816123269494633092268928190793718976817607180836613447516223774660034714017161000435018097860955939963273811 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanH0) - ((q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanP6) / (13 : Rat))) = q11EdgeS005G028082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (455714052767626352173218086559962193782058672523904514323119502019502283110821470687774335167795278870778074684370931146801746232021683172271462034749380754861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (455714052767626352173218086559962193782058672523904514323119502019502283110821470687774335167795278870778074684370931146801746232021683172271462034749380754861 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanH0) + ((q11EdgeS005G028082P01AtanDown * q11EdgeS005G028082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P01AtanUp - q11EdgeS005G028082P01AtanDown)) = q11EdgeS005G028082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_98d5fd7eaf6243ee : q11EdgeS005G028082P01AtanShifted.lo = N3.frac (803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3dba46b947156270 : q11EdgeS005G028082P01AtanShifted.hi = N3.frac (160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P01AtanShifted_exact : atanS q11EdgeS005G028082P01AtanReduced = q11EdgeS005G028082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G028082P01AtanReduced q11EdgeS005G028082P01AtanRatio q11EdgeS005G028082P01AtanIndex q11EdgeS005G028082P01AtanSeries q11EdgeS005G028082P01AtanShifted
    q11EdgeS005G028082P01AtanIndex_exact q11EdgeS005G028082P01AtanRatio_exact q11EdgeS005G028082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P01AtanSeries.lo = N3.frac (455714052752002000670347865935208431232113431057380816123269494633092268928190793718976817607180836613447516223774660034714017161000435018097860955939963273811) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6aae309b274632c
  have hBridge9 : q11EdgeS005G028082P01AtanSeries.hi = N3.frac (455714052767626352173218086559962193782058672523904514323119502019502283110821470687774335167795278870778074684370931146801746232021683172271462034749380754861) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77cc9c04e325b305
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (455714052752002000670347865935208431232113431057380816123269494633092268928190793718976817607180836613447516223774660034714017161000435018097860955939963273811 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G028082P01AtanSeries.lo) = N3.frac (803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (455714052767626352173218086559962193782058672523904514323119502019502283110821470687774335167795278870778074684370931146801746232021683172271462034749380754861 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G028082P01AtanSeries.hi) = N3.frac (160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G028082P01AtanShifted.lo = N3.frac (803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98d5fd7eaf6243ee
  have hBridge21 : q11EdgeS005G028082P01AtanShifted.hi = N3.frac (160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3dba46b947156270
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G028082P01AtanSeries.lo) = q11EdgeS005G028082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G028082P01AtanSeries.hi) = q11EdgeS005G028082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G028082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3550eb9806a8fd49 : q11EdgeS005G028082P01AtanPositive.lo = N3.frac (803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35628c09efbe5aa2 : q11EdgeS005G028082P01AtanPositive.hi = N3.frac (160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P01AtanPositive_exact : atanP q11EdgeS005G028082P01AtanMagnitude = q11EdgeS005G028082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082P01AtanMagnitude q11EdgeS005G028082P01AtanReduced q11EdgeS005G028082P01AtanShifted q11EdgeS005G028082P01AtanPositive
    q11EdgeS005G028082P01AtanReduced_exact q11EdgeS005G028082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P01AtanMagnitude = N3.frac (376230173604705516199) (705062326337500000000) := by simp only [q11EdgeS005G028082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (705062326337500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (376230173604705516199 : Int) * 1 ≤ (1 : Int) * 705062326337500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G028082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P01AtanShifted.lo = N3.frac (803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98d5fd7eaf6243ee
  have hBridge10 : q11EdgeS005G028082P01AtanShifted.hi = N3.frac (160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3dba46b947156270
  have hBridge11 : q11EdgeS005G028082P01AtanPositive.lo = N3.frac (803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3550eb9806a8fd49
  have hBridge12 : q11EdgeS005G028082P01AtanPositive.hi = N3.frac (160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35628c09efbe5aa2
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G028082P01AtanShifted.lo = q11EdgeS005G028082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt19 : (160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G028082P01AtanShifted.hi = q11EdgeS005G028082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G028082P01AtanValue_exact : atanI q11EdgeS005G028082P01AtanArgument = q11EdgeS005G028082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G028082P01AtanArgument q11EdgeS005G028082P01AtanMagnitude q11EdgeS005G028082P01AtanPositive q11EdgeS005G028082P01AtanValue
    q11EdgeS005G028082P01AtanMagnitude_exact q11EdgeS005G028082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P01AtanArgument = N3.frac (-376230173604705516199) (705062326337500000000) := by simp only [q11EdgeS005G028082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (705062326337500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-376230173604705516199 : Int) * 1 < (0 : Int) * 705062326337500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G028082P01AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P01AtanPositive.lo = N3.frac (803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3550eb9806a8fd49
  have hBridge10 : q11EdgeS005G028082P01AtanPositive.hi = N3.frac (160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35628c09efbe5aa2
  have hBridge11 : (-q11EdgeS005G028082P01AtanPositive.hi) = N3.frac (-160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt13 : (-538952847219 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (-160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 306105371002704487375163691638634740155338366757478790430071734435914764401731274272246538328734546615774163697400541428502359565203422922518138301427081954885380415177097216 rfl
  have hInt14 : (-160613798595539573349290486194115831306196073295226263942305454246628792009031725706179532026195467299590421201376160389932859220869052224553129595180080241537017948253482809 : Int) * 1099511627776 < ((-538952847219 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21561028847699313813156597013807934981547502051431994997205731510508228618376648671568797913088459515029593383768221679520287815039704922120047310269455645114619584822902783 rfl
  have hBridge15 : (rdn (-q11EdgeS005G028082P01AtanPositive.hi)) = N3.frac (-538952847219) 1099511627776 := root129_rdn_cert (-538952847219 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G028082P01AtanPositive.lo) = N3.frac (-803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-538952847217 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1530526857710232960451492978565438095169884962394858885703285465497615861505279101306904694152566359978669490046837484057577957783207857599386055505080211252845313683481427967 rfl
  have hInt19 : (-803068992976207812470935026722414921095333599029973398423412077940047547770832273381112681323807701056384945976386916801051471369630902888225519377326839693575386056861275107 : Int) * 1099511627776 ≤ (-538952847217 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 107805141541786045490108464696775280514544381649695041433101864234499103595260513412171987056548670675349295359006331482535279118007781623804872553402476747154686316518572032 rfl
  have hBridge20 : (rup (-q11EdgeS005G028082P01AtanPositive.lo)) = N3.frac (-538952847217) 1099511627776 := root129_rup_cert (-538952847217 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G028082P01AtanValue.lo = N3.frac (-538952847219) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G028082P01AtanValue.hi = N3.frac (-538952847217) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-538952847219 : Int) * 1099511627776 = (-538952847219 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G028082P01AtanPositive.hi)) = q11EdgeS005G028082P01AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-538952847217 : Int) * 1099511627776 = (-538952847217 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G028082P01AtanPositive.lo)) = q11EdgeS005G028082P01AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G028082P01 : EV := ⟨⟨((80185367283 : Rat) / 549755813888), ((160370734569 : Rat) / 1099511627776)⟩, ⟨((-802223928745 : Rat) / 2199023255552), ((-802223928743 : Rat) / 2199023255552)⟩, ⟨((-538952847219 : Rat) / 1099511627776), ((-538952847217 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G028082P01AtU_exact : edge q11EdgeS005G028082P01U q11EdgeS005G028082Y = q11EdgeS005G028082P01 := by
  refine q11Edge082_exact q11EdgeS005G028082P01U q11EdgeS005G028082Y q11EdgeS005G028082P01LogArgument q11EdgeS005G028082P01AtanArgument q11EdgeS005G028082P01LogValue q11EdgeS005G028082P01AtanValue q11EdgeS005G028082P01
    q11EdgeS005G028082P01LogArgument_exact q11EdgeS005G028082P01AtanArgument_exact q11EdgeS005G028082P01LogValue_exact q11EdgeS005G028082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P01U = N3.frac (-2633611215232938613393) (8056904446368885402500) := by simp only [q11EdgeS005G028082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-2633611215232938613393 : Int) * 1 < (0 : Int) * 8056904446368885402500 := by decide +kernel
  have hBridge19 : q11EdgeS005G028082P01U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3222761778547554161 ≤ (1974174513745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G028082P01LogValue.lo = N3.frac (-802223928745) (1099511627776) := by simp only [q11EdgeS005G028082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G028082P01LogValue.hi = N3.frac (-802223928743) (1099511627776) := by simp only [q11EdgeS005G028082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-802223928745 : Int) * (2199023255552 : Int) = (-802223928745 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P01LogValue.lo) = N3.frac (-802223928745) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-802223928743 : Int) * (2199023255552 : Int) = (-802223928743 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P01LogValue.hi) = N3.frac (-802223928743) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G028082P01AtanValue.lo = N3.frac (-538952847219) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G028082P01AtanValue.hi = N3.frac (-538952847217) (1099511627776) := by simp only [q11EdgeS005G028082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-802223928743 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3001247184295 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P01LogValue.hi) - (1 : Rat)) = N3.frac (-3001247184295) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8056904446368885402500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3543464049065098112584631975936000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-2633611215232938613393 : Int) * (-3001247184295 : Int) * (3543464049065098112584631975936000 : Int) = (1580823648849118045196864565252587 : Int) * 8056904446368885402500 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P01LogValue.hi) - (1 : Rat))) = N3.frac (1580823648849118045196864565252587) (3543464049065098112584631975936000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1974174513745000000 : Int) * (-538952847219 : Int) * (55366625766642158009134874624 : Int) = (-16624796485782071883205546875 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G028082Y * q11EdgeS005G028082P01AtanValue.lo) = N3.frac (-16624796485782071883205546875) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3543464049065098112584631975936000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3543464049065098112584631975936000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1580823648849118045196864565252587 : Int) * 55366625766642158009134874624 + (-16624796485782071883205546875 : Int) * 3543464049065098112584631975936000) * (3543464049065098112584631975936000 : Int) = (516836673759065444671709565252587 : Int) * 3543464049065098112584631975936000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P01AtanValue.lo)) = N3.frac (516836673759065444671709565252587) (3543464049065098112584631975936000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-802223928745 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3001247184297 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P01LogValue.lo) - (1 : Rat)) = N3.frac (-3001247184297) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8056904446368885402500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-2633611215232938613393 : Int) * (-3001247184297 : Int) * (17717320245325490562923159879680000 : Int) = (7904118244250857448414788703489721 : Int) * 8056904446368885402500 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P01LogValue.lo) - (1 : Rat))) = N3.frac (7904118244250857448414788703489721) (17717320245325490562923159879680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1974174513745000000 : Int) * (-538952847217 : Int) * (55366625766642158009134874624 : Int) = (-16624796485720378929651015625 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G028082Y * q11EdgeS005G028082P01AtanValue.hi) = N3.frac (-16624796485720378929651015625) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((7904118244250857448414788703489721 : Int) * 55366625766642158009134874624 + (-16624796485720378929651015625 : Int) * 17717320245325490562923159879680000) * (17717320245325490562923159879680000 : Int) = (2584183368820336190926463703489721 : Int) * 17717320245325490562923159879680000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P01AtanValue.hi)) = N3.frac (2584183368820336190926463703489721) (17717320245325490562923159879680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3543464049065098112584631975936000 : Nat) := by decide +kernel
  have hInt79 : (160370734566 : Int) * 3543464049065098112584631975936000 ≤ (516836673759065444671709565252587 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (516836673759065444671709565252587 : Int) * 1099511627776 < ((160370734566 : Int)+1) * 3543464049065098112584631975936000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P01AtanValue.lo))) = N3.frac (160370734566) 1099511627776 := root129_rdn_cert (160370734566 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17717320245325490562923159879680000 : Nat) := by decide +kernel
  have hInt83 : ((160370734569 : Int)-1) * 17717320245325490562923159879680000 < (2584183368820336190926463703489721 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2584183368820336190926463703489721 : Int) * 1099511627776 ≤ (160370734569 : Int) * 17717320245325490562923159879680000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P01AtanValue.hi))) = N3.frac (160370734569) 1099511627776 := root129_rup_cert (160370734569 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G028082P01.g.lo = N3.frac (80185367283) (549755813888) := by simp only [q11EdgeS005G028082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (160370734566 : Int) * 549755813888 = (80185367283 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P01AtanValue.lo))) = q11EdgeS005G028082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G028082P01.g.hi = N3.frac (160370734569) (1099511627776) := by simp only [q11EdgeS005G028082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (160370734569 : Int) * 1099511627776 = (160370734569 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G028082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P01AtanValue.hi))) = q11EdgeS005G028082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G028082P01.l.lo = N3.frac (-802223928745) (2199023255552) := by simp only [q11EdgeS005G028082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-802223928745 : Int) * 2199023255552 = (-802223928745 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P01LogValue.lo) = q11EdgeS005G028082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G028082P01.l.hi = N3.frac (-802223928743) (2199023255552) := by simp only [q11EdgeS005G028082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-802223928743 : Int) * 2199023255552 = (-802223928743 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P01LogValue.hi) = q11EdgeS005G028082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G028082P01.a.lo = N3.frac (-538952847219) (1099511627776) := by simp only [q11EdgeS005G028082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-538952847219 : Int) * 1099511627776 = (-538952847219 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G028082P01AtanValue.lo = q11EdgeS005G028082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G028082P01.a.hi = N3.frac (-538952847217) (1099511627776) := by simp only [q11EdgeS005G028082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-538952847217 : Int) * 1099511627776 = (-538952847217 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G028082P01AtanValue.hi = q11EdgeS005G028082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G028082P01_exact : edge (q11EdgeS005G028082X - pinnedEdge 1) q11EdgeS005G028082Y = q11EdgeS005G028082P01 := by
  rw [q11EdgeS005G028082P01U_exact]
  exact q11EdgeS005G028082P01AtU_exact

end Li2Lean.P0.Q11Data
end
