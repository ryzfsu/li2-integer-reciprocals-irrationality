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

def q11EdgeS005G028082P07U : Rat := ((-2169072387502400666317 : Rat) / 2014226111592221350625)
def q11EdgeS005G028082P07LogArgument : Rat := ((6227283229537984591916580697498765578344489 : Rat) / 4057106828619919737191848466886099187890625)
def q11EdgeS005G028082P07AtanArgument : Rat := ((-2169072387502400666317 : Rat) / 1233859071090625000000)
theorem q11EdgeS005G028082P07U_exact : q11EdgeS005G028082X - pinnedEdge 7 = q11EdgeS005G028082P07U := by
  have hBridge1 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2014226111592221350625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((775455904310786825089 : Int) * 32 - (36 : Int) * 16113808892737770805000) * (2014226111592221350625 : Int) = (-2169072387502400666317 : Int) * 16113808892737770805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082X - pinnedEdge 7) = N3.frac (-2169072387502400666317) (2014226111592221350625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G028082P07U = N3.frac (-2169072387502400666317) (2014226111592221350625) := by simp only [q11EdgeS005G028082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2014226111592221350625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2014226111592221350625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-2169072387502400666317 : Int) * 2014226111592221350625 = (-2169072387502400666317 : Int) * 2014226111592221350625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G028082X - pinnedEdge 7) = q11EdgeS005G028082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G028082P07LogArgument_exact : q11EdgeS005G028082P07U ^ 2 + q11EdgeS005G028082Y ^ 2 = q11EdgeS005G028082P07LogArgument := by
  have hBridge1 : q11EdgeS005G028082P07U = N3.frac (-2169072387502400666317) (2014226111592221350625) := by simp only [q11EdgeS005G028082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2014226111592221350625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2014226111592221350625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4057106828619919737191848466886099187890625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2169072387502400666317 : Int) * (-2169072387502400666317 : Int) * (4057106828619919737191848466886099187890625 : Int) = (4704875022225364594289617806873765578344489 : Int) * 2014226111592221350625 * 2014226111592221350625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P07U * q11EdgeS005G028082P07U) = N3.frac (4704875022225364594289617806873765578344489) (4057106828619919737191848466886099187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P07U ^ 2) = (q11EdgeS005G028082P07U * q11EdgeS005G028082P07U) := pow_two q11EdgeS005G028082P07U
  have hBridge8 : (q11EdgeS005G028082P07U ^ 2) = N3.frac (4704875022225364594289617806873765578344489) (4057106828619919737191848466886099187890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1974174513745000000 : Int) * (1974174513745000000 : Int) * (10386193481266994527211132075228413921 : Int) = (3897365010720307193925025000000000000 : Int) * 3222761778547554161 * 3222761778547554161 := by decide +kernel
  have hBridge14 : (q11EdgeS005G028082Y * q11EdgeS005G028082Y) = N3.frac (3897365010720307193925025000000000000) (10386193481266994527211132075228413921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G028082Y ^ 2) = (q11EdgeS005G028082Y * q11EdgeS005G028082Y) := pow_two q11EdgeS005G028082Y
  have hBridge16 : (q11EdgeS005G028082Y ^ 2) = N3.frac (3897365010720307193925025000000000000) (10386193481266994527211132075228413921) := hBridge15.trans hBridge14
  have hInt17 : (4057106828619919737191848466886099187890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4057106828619919737191848466886099187890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((4704875022225364594289617806873765578344489 : Int) * 10386193481266994527211132075228413921 + (3897365010720307193925025000000000000 : Int) * 4057106828619919737191848466886099187890625) * (4057106828619919737191848466886099187890625 : Int) = (6227283229537984591916580697498765578344489 : Int) * 4057106828619919737191848466886099187890625 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G028082P07U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = N3.frac (6227283229537984591916580697498765578344489) (4057106828619919737191848466886099187890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082P07LogArgument = N3.frac (6227283229537984591916580697498765578344489) (4057106828619919737191848466886099187890625) := by simp only [q11EdgeS005G028082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (4057106828619919737191848466886099187890625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4057106828619919737191848466886099187890625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6227283229537984591916580697498765578344489 : Int) * 4057106828619919737191848466886099187890625 = (6227283229537984591916580697498765578344489 : Int) * 4057106828619919737191848466886099187890625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G028082P07U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = q11EdgeS005G028082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G028082P07AtanArgument_exact : q11EdgeS005G028082P07U / q11EdgeS005G028082Y = q11EdgeS005G028082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G028082P07U = N3.frac (-2169072387502400666317) (2014226111592221350625) := by simp only [q11EdgeS005G028082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2014226111592221350625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1233859071090625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1974174513745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2169072387502400666317 : Int) * 3222761778547554161 * (1233859071090625000000 : Int) = (-2169072387502400666317 : Int) * 2014226111592221350625 * (1974174513745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P07U / q11EdgeS005G028082Y) = N3.frac (-2169072387502400666317) (1233859071090625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G028082P07AtanArgument = N3.frac (-2169072387502400666317) (1233859071090625000000) := by simp only [q11EdgeS005G028082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1233859071090625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1233859071090625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2169072387502400666317 : Int) * 1233859071090625000000 = (-2169072387502400666317 : Int) * 1233859071090625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P07U / q11EdgeS005G028082Y) = q11EdgeS005G028082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G028082P07LogK : Int := 1
def q11EdgeS005G028082P07LogDown : Rat := ((105478032277 : Rat) / 137438953472)
def q11EdgeS005G028082P07LogUp : Rat := ((843824258217 : Rat) / 1099511627776)
def q11EdgeS005G028082P07LogY : Rat := ((-31960921195 : Rat) / 242916985749)
theorem q11EdgeS005G028082P07LogK_exact : logRed q11EdgeS005G028082P07LogArgument = q11EdgeS005G028082P07LogK := by
  have hBridge1 : q11EdgeS005G028082P07LogArgument = N3.frac (6227283229537984591916580697498765578344489) (4057106828619919737191848466886099187890625) := by simp only [q11EdgeS005G028082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4057106828619919737191848466886099187890625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (995992626251993402416358720242692038989534 : Int) * 6227283229537984591916580697498765578344489 + (-1528756436594088628929833717018125418789581 : Int) * 4057106828619919737191848466886099187890625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G028082P07LogArgument.num = (6227283229537984591916580697498765578344489 : Int) ∧ q11EdgeS005G028082P07LogArgument.den = (4057106828619919737191848466886099187890625 : Nat) := N3.canonical hInt2 (995992626251993402416358720242692038989534) (-1528756436594088628929833717018125418789581) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 6227283229537984591916580697498765578344489 := by decide +kernel
  have hInt6 : (6227283229537984591916580697498765578344489 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 6227283229537984591916580697498765578344489 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 4057106828619919737191848466886099187890625 := by decide +kernel
  have hInt9 : (4057106828619919737191848466886099187890625 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 4057106828619919737191848466886099187890625 = 141 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (4057106828619919737191848466886099187890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8114213657239839474383696933772198375781250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6227283229537984591916580697498765578344489 : Int) * 1 * (8114213657239839474383696933772198375781250 : Int) = (6227283229537984591916580697498765578344489 : Int) * 4057106828619919737191848466886099187890625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P07LogArgument / pow2z (1 : Int)) = N3.frac (6227283229537984591916580697498765578344489) (8114213657239839474383696933772198375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8114213657239839474383696933772198375781250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (6227283229537984591916580697498765578344489 : Int) * 3 ≤ (4 : Int) * 8114213657239839474383696933772198375781250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G028082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (8114213657239839474383696933772198375781250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 8114213657239839474383696933772198375781250 ≤ (6227283229537984591916580697498765578344489 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G028082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 141 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G028082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G028082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6227283229537984591916580697498765578344489 : Int) - (Nat.log2 4057106828619919737191848466886099187890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G028082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G028082P07LogDown_exact : rdn (q11EdgeS005G028082P07LogArgument / pow2z q11EdgeS005G028082P07LogK) = q11EdgeS005G028082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G028082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G028082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P07LogArgument = N3.frac (6227283229537984591916580697498765578344489) (4057106828619919737191848466886099187890625) := by simp only [q11EdgeS005G028082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4057106828619919737191848466886099187890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8114213657239839474383696933772198375781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6227283229537984591916580697498765578344489 : Int) * 1 * (8114213657239839474383696933772198375781250 : Int) = (6227283229537984591916580697498765578344489 : Int) * 4057106828619919737191848466886099187890625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P07LogArgument / pow2z q11EdgeS005G028082P07LogK) = N3.frac (6227283229537984591916580697498765578344489) (8114213657239839474383696933772198375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8114213657239839474383696933772198375781250 : Nat) := by decide +kernel
  have hInt17 : (843824258216 : Int) * 8114213657239839474383696933772198375781250 ≤ (6227283229537984591916580697498765578344489 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6227283229537984591916580697498765578344489 : Int) * 1099511627776 < ((843824258216 : Int)+1) * 8114213657239839474383696933772198375781250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G028082P07LogArgument / pow2z q11EdgeS005G028082P07LogK)) = N3.frac (843824258216) 1099511627776 := root129_rdn_cert (843824258216 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082P07LogDown = N3.frac (105478032277) (137438953472) := by simp only [q11EdgeS005G028082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (843824258216 : Int) * 137438953472 = (105478032277 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G028082P07LogArgument / pow2z q11EdgeS005G028082P07LogK)) = q11EdgeS005G028082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082P07LogUp_exact : rup (q11EdgeS005G028082P07LogArgument / pow2z q11EdgeS005G028082P07LogK) = q11EdgeS005G028082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G028082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G028082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P07LogArgument = N3.frac (6227283229537984591916580697498765578344489) (4057106828619919737191848466886099187890625) := by simp only [q11EdgeS005G028082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4057106828619919737191848466886099187890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8114213657239839474383696933772198375781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6227283229537984591916580697498765578344489 : Int) * 1 * (8114213657239839474383696933772198375781250 : Int) = (6227283229537984591916580697498765578344489 : Int) * 4057106828619919737191848466886099187890625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P07LogArgument / pow2z q11EdgeS005G028082P07LogK) = N3.frac (6227283229537984591916580697498765578344489) (8114213657239839474383696933772198375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8114213657239839474383696933772198375781250 : Nat) := by decide +kernel
  have hInt17 : ((843824258217 : Int)-1) * 8114213657239839474383696933772198375781250 < (6227283229537984591916580697498765578344489 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6227283229537984591916580697498765578344489 : Int) * 1099511627776 ≤ (843824258217 : Int) * 8114213657239839474383696933772198375781250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G028082P07LogArgument / pow2z q11EdgeS005G028082P07LogK)) = N3.frac (843824258217) 1099511627776 := root129_rup_cert (843824258217 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082P07LogUp = N3.frac (843824258217) (1099511627776) := by simp only [q11EdgeS005G028082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (843824258217 : Int) * 1099511627776 = (843824258217 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G028082P07LogArgument / pow2z q11EdgeS005G028082P07LogK)) = q11EdgeS005G028082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082P07LogY_exact : logCoordinate q11EdgeS005G028082P07LogDown = q11EdgeS005G028082P07LogY := by
  have hBridge1 : q11EdgeS005G028082P07LogDown = N3.frac (105478032277) (137438953472) := by simp only [q11EdgeS005G028082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((105478032277 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-31960921195 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082P07LogDown - (1 : Rat)) = N3.frac (-31960921195) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((105478032277 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (242916985749 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P07LogDown + (1 : Rat)) = N3.frac (242916985749) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-31960921195 : Int) * 137438953472 * (242916985749 : Int) = (-31960921195 : Int) * 137438953472 * (242916985749 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G028082P07LogDown - (1 : Rat)) / (q11EdgeS005G028082P07LogDown + (1 : Rat))) = N3.frac (-31960921195) (242916985749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G028082P07LogDown = ((q11EdgeS005G028082P07LogDown - (1 : Rat)) / (q11EdgeS005G028082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G028082P07LogDown = N3.frac (-31960921195) (242916985749) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G028082P07LogY = N3.frac (-31960921195) (242916985749) := by simp only [q11EdgeS005G028082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-31960921195 : Int) * 242916985749 = (-31960921195 : Int) * 242916985749 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G028082P07LogDown = q11EdgeS005G028082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G028082P07LogH0 : Rat := ((2638610546849974781291205158952048076155548488391041903997289789397316329137232863512991639336786046203128958548812 : Rat) / 2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337)
def q11EdgeS005G028082P07LogH1 : Rat := ((14974653498653048599740832220830720258676696123593650901637019873476672343692363470455479539 : Rat) / 44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337)
def q11EdgeS005G028082P07LogH2 : Rat := ((762830918417422066970706789589547931968767974274649654123294819935712 : Rat) / 3766940286731579978921695597300951411672228114737802391983839921671685)
def q11EdgeS005G028082P07LogH3 : Rat := ((12941751581488354478624074646912957209341592237 : Rat) / 89371902798241365732912635113992516767825671359)
def q11EdgeS005G028082P07LogH4 : Rat := ((24381066147106502298268 : Rat) / 216365093873059520000337)
def q11EdgeS005G028082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P07LogP1 : Rat := ((1021500483633000228025 : Rat) / 59008661965379869091001)
def q11EdgeS005G028082P07LogP2 : Rat := ((1043463238062453366733984560829701995400625 : Rat) / 3482022186944468794788803965480227926019182001)
def q11EdgeS005G028082P07LogP3 : Rat := ((1065898202334052565912979201735624645569833062283268126227515625 : Rat) / 205469470185358907941183396216415531545757897167516494108209450273001)
def q11EdgeS005G028082P07LogP4 : Rat := ((1088815529187780228556390451987147190762021159763241608246404929871778748654250390625 : Rat) / 12124478510373541191770614488743679462052385474329997072227887305819552871113887801162364001)
def q11EdgeS005G028082P07LogP5 : Rat := ((1112225589652438579421229167161240937834294738875969036109406311910745160814772455936865831026070322265625 : Rat) / 715449253925144752695792185828086412454104521440348934438512483682554771551788958722209363684668571809272155455001)
def q11EdgeS005G028082P07LogP6 : Rat := ((1136138977738964862871853155979840492215951405317234666852349220510168488949078697518020923295852555829635225510700859619140625 : Rat) / 42217703178252093183265411939921910237221933842405865034121119692025869563600396082368963965571548588405974744304225885373076193429546001)
theorem q11EdgeS005G028082P07LogH6_exact : hsum (q11EdgeS005G028082P07LogY ^ 2) 6 0 = q11EdgeS005G028082P07LogH6 := by
  have hBridge1 : q11EdgeS005G028082P07LogY = N3.frac (-31960921195) (242916985749) := by simp only [q11EdgeS005G028082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-31960921195 : Int) * (-31960921195 : Int) * (59008661965379869091001 : Int) = (1021500483633000228025 : Int) * 242916985749 * 242916985749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) = N3.frac (1021500483633000228025) (59008661965379869091001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P07LogY ^ 2) = (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) := pow_two q11EdgeS005G028082P07LogY
  have hBridge8 : (q11EdgeS005G028082P07LogY ^ 2) = N3.frac (1021500483633000228025) (59008661965379869091001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G028082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G028082P07LogH5_exact : hsum (q11EdgeS005G028082P07LogY ^ 2) 5 1 = q11EdgeS005G028082P07LogH5 := by
  have hBridge1 : q11EdgeS005G028082P07LogY = N3.frac (-31960921195) (242916985749) := by simp only [q11EdgeS005G028082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-31960921195 : Int) * (-31960921195 : Int) * (59008661965379869091001 : Int) = (1021500483633000228025 : Int) * 242916985749 * 242916985749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) = N3.frac (1021500483633000228025) (59008661965379869091001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P07LogY ^ 2) = (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) := pow_two q11EdgeS005G028082P07LogY
  have hBridge8 : (q11EdgeS005G028082P07LogY ^ 2) = N3.frac (1021500483633000228025) (59008661965379869091001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1021500483633000228025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 59008661965379869091001 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH6)) = q11EdgeS005G028082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P07LogY ^ 2) 5 0 q11EdgeS005G028082P07LogH6 q11EdgeS005G028082P07LogH5 q11EdgeS005G028082P07LogH6_exact hBridge32
theorem q11EdgeS005G028082P07LogH4_exact : hsum (q11EdgeS005G028082P07LogY ^ 2) 4 2 = q11EdgeS005G028082P07LogH4 := by
  have hBridge1 : q11EdgeS005G028082P07LogY = N3.frac (-31960921195) (242916985749) := by simp only [q11EdgeS005G028082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-31960921195 : Int) * (-31960921195 : Int) * (59008661965379869091001 : Int) = (1021500483633000228025 : Int) * 242916985749 * 242916985749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) = N3.frac (1021500483633000228025) (59008661965379869091001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P07LogY ^ 2) = (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) := pow_two q11EdgeS005G028082P07LogY
  have hBridge8 : (q11EdgeS005G028082P07LogY ^ 2) = N3.frac (1021500483633000228025) (59008661965379869091001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P07LogH4 = N3.frac (24381066147106502298268) (216365093873059520000337) := by simp only [q11EdgeS005G028082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (649095281619178560001011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1021500483633000228025 : Int) * (1 : Int) * (649095281619178560001011 : Int) = (1021500483633000228025 : Int) * 59008661965379869091001 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH5) = N3.frac (1021500483633000228025) (649095281619178560001011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (649095281619178560001011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (216365093873059520000337 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 649095281619178560001011 + (1021500483633000228025 : Int) * 9) * (216365093873059520000337 : Int) = (24381066147106502298268 : Int) * 9 * 649095281619178560001011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH5)) = N3.frac (24381066147106502298268) (216365093873059520000337) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (216365093873059520000337 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (216365093873059520000337 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (24381066147106502298268 : Int) * 216365093873059520000337 = (24381066147106502298268 : Int) * 216365093873059520000337 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH5)) = q11EdgeS005G028082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P07LogY ^ 2) 4 1 q11EdgeS005G028082P07LogH5 q11EdgeS005G028082P07LogH4 q11EdgeS005G028082P07LogH5_exact hBridge32
theorem q11EdgeS005G028082P07LogH3_exact : hsum (q11EdgeS005G028082P07LogY ^ 2) 3 3 = q11EdgeS005G028082P07LogH3 := by
  have hBridge1 : q11EdgeS005G028082P07LogY = N3.frac (-31960921195) (242916985749) := by simp only [q11EdgeS005G028082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-31960921195 : Int) * (-31960921195 : Int) * (59008661965379869091001 : Int) = (1021500483633000228025 : Int) * 242916985749 * 242916985749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) = N3.frac (1021500483633000228025) (59008661965379869091001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P07LogY ^ 2) = (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) := pow_two q11EdgeS005G028082P07LogY
  have hBridge8 : (q11EdgeS005G028082P07LogY ^ 2) = N3.frac (1021500483633000228025) (59008661965379869091001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P07LogH3 = N3.frac (12941751581488354478624074646912957209341592237) (89371902798241365732912635113992516767825671359) := by simp only [q11EdgeS005G028082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P07LogH4 = N3.frac (24381066147106502298268) (216365093873059520000337) := by simp only [q11EdgeS005G028082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (216365093873059520000337 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12767414685463052247558947873427502395403667337 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1021500483633000228025 : Int) * (24381066147106502298268 : Int) * (12767414685463052247558947873427502395403667337 : Int) = (24905270860757461580732396212207830562560700 : Int) * 59008661965379869091001 * 216365093873059520000337 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH4) = N3.frac (24905270860757461580732396212207830562560700) (12767414685463052247558947873427502395403667337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12767414685463052247558947873427502395403667337 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (89371902798241365732912635113992516767825671359 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12767414685463052247558947873427502395403667337 + (24905270860757461580732396212207830562560700 : Int) * 7) * (89371902798241365732912635113992516767825671359 : Int) = (12941751581488354478624074646912957209341592237 : Int) * 7 * 12767414685463052247558947873427502395403667337 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH4)) = N3.frac (12941751581488354478624074646912957209341592237) (89371902798241365732912635113992516767825671359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89371902798241365732912635113992516767825671359 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (89371902798241365732912635113992516767825671359 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12941751581488354478624074646912957209341592237 : Int) * 89371902798241365732912635113992516767825671359 = (12941751581488354478624074646912957209341592237 : Int) * 89371902798241365732912635113992516767825671359 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH4)) = q11EdgeS005G028082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P07LogY ^ 2) 3 2 q11EdgeS005G028082P07LogH4 q11EdgeS005G028082P07LogH3 q11EdgeS005G028082P07LogH4_exact hBridge32
theorem q11EdgeS005G028082P07LogH2_exact : hsum (q11EdgeS005G028082P07LogY ^ 2) 2 4 = q11EdgeS005G028082P07LogH2 := by
  have hBridge1 : q11EdgeS005G028082P07LogY = N3.frac (-31960921195) (242916985749) := by simp only [q11EdgeS005G028082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-31960921195 : Int) * (-31960921195 : Int) * (59008661965379869091001 : Int) = (1021500483633000228025 : Int) * 242916985749 * 242916985749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) = N3.frac (1021500483633000228025) (59008661965379869091001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P07LogY ^ 2) = (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) := pow_two q11EdgeS005G028082P07LogY
  have hBridge8 : (q11EdgeS005G028082P07LogY ^ 2) = N3.frac (1021500483633000228025) (59008661965379869091001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P07LogH2 = N3.frac (762830918417422066970706789589547931968767974274649654123294819935712) (3766940286731579978921695597300951411672228114737802391983839921671685) := by simp only [q11EdgeS005G028082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P07LogH3 = N3.frac (12941751581488354478624074646912957209341592237) (89371902798241365732912635113992516767825671359) := by simp only [q11EdgeS005G028082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (89371902798241365732912635113992516767825671359 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (753388057346315995784339119460190282334445622947560478396767984334337 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1021500483633000228025 : Int) * (12941751581488354478624074646912957209341592237 : Int) * (753388057346315995784339119460190282334445622947560478396767984334337 : Int) = (1888572214221214237273534025871529926864470265417835145305367120275 : Int) * 59008661965379869091001 * 89371902798241365732912635113992516767825671359 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH3) = N3.frac (1888572214221214237273534025871529926864470265417835145305367120275) (753388057346315995784339119460190282334445622947560478396767984334337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (753388057346315995784339119460190282334445622947560478396767984334337 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3766940286731579978921695597300951411672228114737802391983839921671685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 753388057346315995784339119460190282334445622947560478396767984334337 + (1888572214221214237273534025871529926864470265417835145305367120275 : Int) * 5) * (3766940286731579978921695597300951411672228114737802391983839921671685 : Int) = (762830918417422066970706789589547931968767974274649654123294819935712 : Int) * 5 * 753388057346315995784339119460190282334445622947560478396767984334337 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH3)) = N3.frac (762830918417422066970706789589547931968767974274649654123294819935712) (3766940286731579978921695597300951411672228114737802391983839921671685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3766940286731579978921695597300951411672228114737802391983839921671685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3766940286731579978921695597300951411672228114737802391983839921671685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (762830918417422066970706789589547931968767974274649654123294819935712 : Int) * 3766940286731579978921695597300951411672228114737802391983839921671685 = (762830918417422066970706789589547931968767974274649654123294819935712 : Int) * 3766940286731579978921695597300951411672228114737802391983839921671685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH3)) = q11EdgeS005G028082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P07LogY ^ 2) 2 3 q11EdgeS005G028082P07LogH3 q11EdgeS005G028082P07LogH2 q11EdgeS005G028082P07LogH3_exact hBridge32
theorem q11EdgeS005G028082P07LogH1_exact : hsum (q11EdgeS005G028082P07LogY ^ 2) 1 5 = q11EdgeS005G028082P07LogH1 := by
  have hBridge1 : q11EdgeS005G028082P07LogY = N3.frac (-31960921195) (242916985749) := by simp only [q11EdgeS005G028082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-31960921195 : Int) * (-31960921195 : Int) * (59008661965379869091001 : Int) = (1021500483633000228025 : Int) * 242916985749 * 242916985749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) = N3.frac (1021500483633000228025) (59008661965379869091001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P07LogY ^ 2) = (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) := pow_two q11EdgeS005G028082P07LogY
  have hBridge8 : (q11EdgeS005G028082P07LogY ^ 2) = N3.frac (1021500483633000228025) (59008661965379869091001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P07LogH1 = N3.frac (14974653498653048599740832220830720258676696123593650901637019873476672343692363470455479539) (44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337) := by simp only [q11EdgeS005G028082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P07LogH2 = N3.frac (762830918417422066970706789589547931968767974274649654123294819935712) (3766940286731579978921695597300951411672228114737802391983839921671685) := by simp only [q11EdgeS005G028082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3766940286731579978921695597300951411672228114737802391983839921671685 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1021500483633000228025 : Int) * (762830918417422066970706789589547931968767974274649654123294819935712 : Int) * (44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337 : Int) = (155846430418720476465636734588445360612669432745876702247379833030552167886500602368145760 : Int) * 59008661965379869091001 * 3766940286731579978921695597300951411672228114737802391983839921671685 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH2) = N3.frac (155846430418720476465636734588445360612669432745876702247379833030552167886500602368145760) (44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337 + (155846430418720476465636734588445360612669432745876702247379833030552167886500602368145760 : Int) * 3) * (44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337 : Int) = (14974653498653048599740832220830720258676696123593650901637019873476672343692363470455479539 : Int) * 3 * 44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH2)) = N3.frac (14974653498653048599740832220830720258676696123593650901637019873476672343692363470455479539) (44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (14974653498653048599740832220830720258676696123593650901637019873476672343692363470455479539 : Int) * 44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337 = (14974653498653048599740832220830720258676696123593650901637019873476672343692363470455479539 : Int) * 44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH2)) = q11EdgeS005G028082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P07LogY ^ 2) 1 4 q11EdgeS005G028082P07LogH2 q11EdgeS005G028082P07LogH1 q11EdgeS005G028082P07LogH2_exact hBridge32
theorem q11EdgeS005G028082P07LogH0_exact : hsum (q11EdgeS005G028082P07LogY ^ 2) 0 6 = q11EdgeS005G028082P07LogH0 := by
  have hBridge1 : q11EdgeS005G028082P07LogY = N3.frac (-31960921195) (242916985749) := by simp only [q11EdgeS005G028082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-31960921195 : Int) * (-31960921195 : Int) * (59008661965379869091001 : Int) = (1021500483633000228025 : Int) * 242916985749 * 242916985749 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) = N3.frac (1021500483633000228025) (59008661965379869091001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P07LogY ^ 2) = (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) := pow_two q11EdgeS005G028082P07LogY
  have hBridge8 : (q11EdgeS005G028082P07LogY ^ 2) = N3.frac (1021500483633000228025) (59008661965379869091001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P07LogH0 = N3.frac (2638610546849974781291205158952048076155548488391041903997289789397316329137232863512991639336786046203128958548812) (2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337) := by simp only [q11EdgeS005G028082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P07LogH1 = N3.frac (14974653498653048599740832220830720258676696123593650901637019873476672343692363470455479539) (44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337) := by simp only [q11EdgeS005G028082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1021500483633000228025 : Int) * (14974653498653048599740832220830720258676696123593650901637019873476672343692363470455479539 : Int) * (2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337 : Int) = (15296615791110688073300477582397897157165243109762477722744015894615500114006681531557305826334616235797721880475 : Int) * 59008661965379869091001 * 44456421204702984369825586458726824694192080072543322598168920121338360527417588604262001337 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH1) = N3.frac (15296615791110688073300477582397897157165243109762477722744015894615500114006681531557305826334616235797721880475) (2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337 + (15296615791110688073300477582397897157165243109762477722744015894615500114006681531557305826334616235797721880475 : Int) * 1) * (2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337 : Int) = (2638610546849974781291205158952048076155548488391041903997289789397316329137232863512991639336786046203128958548812 : Int) * 1 * 2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH1)) = N3.frac (2638610546849974781291205158952048076155548488391041903997289789397316329137232863512991639336786046203128958548812) (2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2638610546849974781291205158952048076155548488391041903997289789397316329137232863512991639336786046203128958548812 : Int) * 2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337 = (2638610546849974781291205158952048076155548488391041903997289789397316329137232863512991639336786046203128958548812 : Int) * 2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P07LogY ^ 2) * q11EdgeS005G028082P07LogH1)) = q11EdgeS005G028082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P07LogY ^ 2) 0 5 q11EdgeS005G028082P07LogH1 q11EdgeS005G028082P07LogH0 q11EdgeS005G028082P07LogH1_exact hBridge32
theorem q11EdgeS005G028082P07LogP0_exact : (q11EdgeS005G028082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P07LogP0 := by
  have hBridge1 : q11EdgeS005G028082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G028082P07LogP1_exact : (q11EdgeS005G028082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P07LogP1 := by
  have hBridge1 : q11EdgeS005G028082P07LogP1 = N3.frac (1021500483633000228025) (59008661965379869091001) := by simp only [q11EdgeS005G028082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P07LogY = N3.frac (-31960921195) (242916985749) := by simp only [q11EdgeS005G028082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-31960921195 : Int) * (-31960921195 : Int) * (59008661965379869091001 : Int) = (1021500483633000228025 : Int) * 242916985749 * 242916985749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) = N3.frac (1021500483633000228025) (59008661965379869091001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P07LogY ^ 2) = (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) := pow_two q11EdgeS005G028082P07LogY
  have hBridge10 : (q11EdgeS005G028082P07LogY ^ 2) = N3.frac (1021500483633000228025) (59008661965379869091001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1021500483633000228025 : Int) * (59008661965379869091001 : Int) = (1021500483633000228025 : Int) * 1 * 59008661965379869091001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P07LogP0 * (q11EdgeS005G028082P07LogY ^ 2)) = N3.frac (1021500483633000228025) (59008661965379869091001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1021500483633000228025 : Int) * 59008661965379869091001 = (1021500483633000228025 : Int) * 59008661965379869091001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P07LogP0 * (q11EdgeS005G028082P07LogY ^ 2)) = q11EdgeS005G028082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P07LogY ^ 2) 0 q11EdgeS005G028082P07LogP0 q11EdgeS005G028082P07LogP1 q11EdgeS005G028082P07LogP0_exact hBridge19
theorem q11EdgeS005G028082P07LogP2_exact : (q11EdgeS005G028082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P07LogP2 := by
  have hBridge1 : q11EdgeS005G028082P07LogP2 = N3.frac (1043463238062453366733984560829701995400625) (3482022186944468794788803965480227926019182001) := by simp only [q11EdgeS005G028082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P07LogP1 = N3.frac (1021500483633000228025) (59008661965379869091001) := by simp only [q11EdgeS005G028082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P07LogY = N3.frac (-31960921195) (242916985749) := by simp only [q11EdgeS005G028082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-31960921195 : Int) * (-31960921195 : Int) * (59008661965379869091001 : Int) = (1021500483633000228025 : Int) * 242916985749 * 242916985749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) = N3.frac (1021500483633000228025) (59008661965379869091001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P07LogY ^ 2) = (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) := pow_two q11EdgeS005G028082P07LogY
  have hBridge10 : (q11EdgeS005G028082P07LogY ^ 2) = N3.frac (1021500483633000228025) (59008661965379869091001) := hBridge9.trans hBridge8
  have hInt11 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3482022186944468794788803965480227926019182001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1021500483633000228025 : Int) * (1021500483633000228025 : Int) * (3482022186944468794788803965480227926019182001 : Int) = (1043463238062453366733984560829701995400625 : Int) * 59008661965379869091001 * 59008661965379869091001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P07LogP1 * (q11EdgeS005G028082P07LogY ^ 2)) = N3.frac (1043463238062453366733984560829701995400625) (3482022186944468794788803965480227926019182001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3482022186944468794788803965480227926019182001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3482022186944468794788803965480227926019182001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1043463238062453366733984560829701995400625 : Int) * 3482022186944468794788803965480227926019182001 = (1043463238062453366733984560829701995400625 : Int) * 3482022186944468794788803965480227926019182001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P07LogP1 * (q11EdgeS005G028082P07LogY ^ 2)) = q11EdgeS005G028082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P07LogY ^ 2) 1 q11EdgeS005G028082P07LogP1 q11EdgeS005G028082P07LogP2 q11EdgeS005G028082P07LogP1_exact hBridge19
theorem q11EdgeS005G028082P07LogP3_exact : (q11EdgeS005G028082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P07LogP3 := by
  have hBridge1 : q11EdgeS005G028082P07LogP3 = N3.frac (1065898202334052565912979201735624645569833062283268126227515625) (205469470185358907941183396216415531545757897167516494108209450273001) := by simp only [q11EdgeS005G028082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P07LogP2 = N3.frac (1043463238062453366733984560829701995400625) (3482022186944468794788803965480227926019182001) := by simp only [q11EdgeS005G028082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P07LogY = N3.frac (-31960921195) (242916985749) := by simp only [q11EdgeS005G028082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-31960921195 : Int) * (-31960921195 : Int) * (59008661965379869091001 : Int) = (1021500483633000228025 : Int) * 242916985749 * 242916985749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) = N3.frac (1021500483633000228025) (59008661965379869091001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P07LogY ^ 2) = (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) := pow_two q11EdgeS005G028082P07LogY
  have hBridge10 : (q11EdgeS005G028082P07LogY ^ 2) = N3.frac (1021500483633000228025) (59008661965379869091001) := hBridge9.trans hBridge8
  have hInt11 : (3482022186944468794788803965480227926019182001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (205469470185358907941183396216415531545757897167516494108209450273001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1043463238062453366733984560829701995400625 : Int) * (1021500483633000228025 : Int) * (205469470185358907941183396216415531545757897167516494108209450273001 : Int) = (1065898202334052565912979201735624645569833062283268126227515625 : Int) * 3482022186944468794788803965480227926019182001 * 59008661965379869091001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P07LogP2 * (q11EdgeS005G028082P07LogY ^ 2)) = N3.frac (1065898202334052565912979201735624645569833062283268126227515625) (205469470185358907941183396216415531545757897167516494108209450273001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (205469470185358907941183396216415531545757897167516494108209450273001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (205469470185358907941183396216415531545757897167516494108209450273001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1065898202334052565912979201735624645569833062283268126227515625 : Int) * 205469470185358907941183396216415531545757897167516494108209450273001 = (1065898202334052565912979201735624645569833062283268126227515625 : Int) * 205469470185358907941183396216415531545757897167516494108209450273001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P07LogP2 * (q11EdgeS005G028082P07LogY ^ 2)) = q11EdgeS005G028082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P07LogY ^ 2) 2 q11EdgeS005G028082P07LogP2 q11EdgeS005G028082P07LogP3 q11EdgeS005G028082P07LogP2_exact hBridge19
theorem q11EdgeS005G028082P07LogP4_exact : (q11EdgeS005G028082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P07LogP4 := by
  have hBridge1 : q11EdgeS005G028082P07LogP4 = N3.frac (1088815529187780228556390451987147190762021159763241608246404929871778748654250390625) (12124478510373541191770614488743679462052385474329997072227887305819552871113887801162364001) := by simp only [q11EdgeS005G028082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P07LogP3 = N3.frac (1065898202334052565912979201735624645569833062283268126227515625) (205469470185358907941183396216415531545757897167516494108209450273001) := by simp only [q11EdgeS005G028082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P07LogY = N3.frac (-31960921195) (242916985749) := by simp only [q11EdgeS005G028082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-31960921195 : Int) * (-31960921195 : Int) * (59008661965379869091001 : Int) = (1021500483633000228025 : Int) * 242916985749 * 242916985749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) = N3.frac (1021500483633000228025) (59008661965379869091001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P07LogY ^ 2) = (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) := pow_two q11EdgeS005G028082P07LogY
  have hBridge10 : (q11EdgeS005G028082P07LogY ^ 2) = N3.frac (1021500483633000228025) (59008661965379869091001) := hBridge9.trans hBridge8
  have hInt11 : (205469470185358907941183396216415531545757897167516494108209450273001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12124478510373541191770614488743679462052385474329997072227887305819552871113887801162364001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1065898202334052565912979201735624645569833062283268126227515625 : Int) * (1021500483633000228025 : Int) * (12124478510373541191770614488743679462052385474329997072227887305819552871113887801162364001 : Int) = (1088815529187780228556390451987147190762021159763241608246404929871778748654250390625 : Int) * 205469470185358907941183396216415531545757897167516494108209450273001 * 59008661965379869091001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P07LogP3 * (q11EdgeS005G028082P07LogY ^ 2)) = N3.frac (1088815529187780228556390451987147190762021159763241608246404929871778748654250390625) (12124478510373541191770614488743679462052385474329997072227887305819552871113887801162364001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12124478510373541191770614488743679462052385474329997072227887305819552871113887801162364001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12124478510373541191770614488743679462052385474329997072227887305819552871113887801162364001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1088815529187780228556390451987147190762021159763241608246404929871778748654250390625 : Int) * 12124478510373541191770614488743679462052385474329997072227887305819552871113887801162364001 = (1088815529187780228556390451987147190762021159763241608246404929871778748654250390625 : Int) * 12124478510373541191770614488743679462052385474329997072227887305819552871113887801162364001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P07LogP3 * (q11EdgeS005G028082P07LogY ^ 2)) = q11EdgeS005G028082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P07LogY ^ 2) 3 q11EdgeS005G028082P07LogP3 q11EdgeS005G028082P07LogP4 q11EdgeS005G028082P07LogP3_exact hBridge19
theorem q11EdgeS005G028082P07LogP5_exact : (q11EdgeS005G028082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P07LogP5 := by
  have hBridge1 : q11EdgeS005G028082P07LogP5 = N3.frac (1112225589652438579421229167161240937834294738875969036109406311910745160814772455936865831026070322265625) (715449253925144752695792185828086412454104521440348934438512483682554771551788958722209363684668571809272155455001) := by simp only [q11EdgeS005G028082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P07LogP4 = N3.frac (1088815529187780228556390451987147190762021159763241608246404929871778748654250390625) (12124478510373541191770614488743679462052385474329997072227887305819552871113887801162364001) := by simp only [q11EdgeS005G028082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P07LogY = N3.frac (-31960921195) (242916985749) := by simp only [q11EdgeS005G028082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-31960921195 : Int) * (-31960921195 : Int) * (59008661965379869091001 : Int) = (1021500483633000228025 : Int) * 242916985749 * 242916985749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) = N3.frac (1021500483633000228025) (59008661965379869091001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P07LogY ^ 2) = (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) := pow_two q11EdgeS005G028082P07LogY
  have hBridge10 : (q11EdgeS005G028082P07LogY ^ 2) = N3.frac (1021500483633000228025) (59008661965379869091001) := hBridge9.trans hBridge8
  have hInt11 : (12124478510373541191770614488743679462052385474329997072227887305819552871113887801162364001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (715449253925144752695792185828086412454104521440348934438512483682554771551788958722209363684668571809272155455001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1088815529187780228556390451987147190762021159763241608246404929871778748654250390625 : Int) * (1021500483633000228025 : Int) * (715449253925144752695792185828086412454104521440348934438512483682554771551788958722209363684668571809272155455001 : Int) = (1112225589652438579421229167161240937834294738875969036109406311910745160814772455936865831026070322265625 : Int) * 12124478510373541191770614488743679462052385474329997072227887305819552871113887801162364001 * 59008661965379869091001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P07LogP4 * (q11EdgeS005G028082P07LogY ^ 2)) = N3.frac (1112225589652438579421229167161240937834294738875969036109406311910745160814772455936865831026070322265625) (715449253925144752695792185828086412454104521440348934438512483682554771551788958722209363684668571809272155455001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (715449253925144752695792185828086412454104521440348934438512483682554771551788958722209363684668571809272155455001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (715449253925144752695792185828086412454104521440348934438512483682554771551788958722209363684668571809272155455001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1112225589652438579421229167161240937834294738875969036109406311910745160814772455936865831026070322265625 : Int) * 715449253925144752695792185828086412454104521440348934438512483682554771551788958722209363684668571809272155455001 = (1112225589652438579421229167161240937834294738875969036109406311910745160814772455936865831026070322265625 : Int) * 715449253925144752695792185828086412454104521440348934438512483682554771551788958722209363684668571809272155455001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P07LogP4 * (q11EdgeS005G028082P07LogY ^ 2)) = q11EdgeS005G028082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P07LogY ^ 2) 4 q11EdgeS005G028082P07LogP4 q11EdgeS005G028082P07LogP5 q11EdgeS005G028082P07LogP4_exact hBridge19
theorem q11EdgeS005G028082P07LogP6_exact : (q11EdgeS005G028082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P07LogP6 := by
  have hBridge1 : q11EdgeS005G028082P07LogP6 = N3.frac (1136138977738964862871853155979840492215951405317234666852349220510168488949078697518020923295852555829635225510700859619140625) (42217703178252093183265411939921910237221933842405865034121119692025869563600396082368963965571548588405974744304225885373076193429546001) := by simp only [q11EdgeS005G028082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P07LogP5 = N3.frac (1112225589652438579421229167161240937834294738875969036109406311910745160814772455936865831026070322265625) (715449253925144752695792185828086412454104521440348934438512483682554771551788958722209363684668571809272155455001) := by simp only [q11EdgeS005G028082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P07LogY = N3.frac (-31960921195) (242916985749) := by simp only [q11EdgeS005G028082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-31960921195 : Int) * (-31960921195 : Int) * (59008661965379869091001 : Int) = (1021500483633000228025 : Int) * 242916985749 * 242916985749 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) = N3.frac (1021500483633000228025) (59008661965379869091001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P07LogY ^ 2) = (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) := pow_two q11EdgeS005G028082P07LogY
  have hBridge10 : (q11EdgeS005G028082P07LogY ^ 2) = N3.frac (1021500483633000228025) (59008661965379869091001) := hBridge9.trans hBridge8
  have hInt11 : (715449253925144752695792185828086412454104521440348934438512483682554771551788958722209363684668571809272155455001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42217703178252093183265411939921910237221933842405865034121119692025869563600396082368963965571548588405974744304225885373076193429546001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1112225589652438579421229167161240937834294738875969036109406311910745160814772455936865831026070322265625 : Int) * (1021500483633000228025 : Int) * (42217703178252093183265411939921910237221933842405865034121119692025869563600396082368963965571548588405974744304225885373076193429546001 : Int) = (1136138977738964862871853155979840492215951405317234666852349220510168488949078697518020923295852555829635225510700859619140625 : Int) * 715449253925144752695792185828086412454104521440348934438512483682554771551788958722209363684668571809272155455001 * 59008661965379869091001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P07LogP5 * (q11EdgeS005G028082P07LogY ^ 2)) = N3.frac (1136138977738964862871853155979840492215951405317234666852349220510168488949078697518020923295852555829635225510700859619140625) (42217703178252093183265411939921910237221933842405865034121119692025869563600396082368963965571548588405974744304225885373076193429546001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42217703178252093183265411939921910237221933842405865034121119692025869563600396082368963965571548588405974744304225885373076193429546001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42217703178252093183265411939921910237221933842405865034121119692025869563600396082368963965571548588405974744304225885373076193429546001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1136138977738964862871853155979840492215951405317234666852349220510168488949078697518020923295852555829635225510700859619140625 : Int) * 42217703178252093183265411939921910237221933842405865034121119692025869563600396082368963965571548588405974744304225885373076193429546001 = (1136138977738964862871853155979840492215951405317234666852349220510168488949078697518020923295852555829635225510700859619140625 : Int) * 42217703178252093183265411939921910237221933842405865034121119692025869563600396082368963965571548588405974744304225885373076193429546001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P07LogP5 * (q11EdgeS005G028082P07LogY ^ 2)) = q11EdgeS005G028082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P07LogY ^ 2) 5 q11EdgeS005G028082P07LogP5 q11EdgeS005G028082P07LogP6 q11EdgeS005G028082P07LogP5_exact hBridge19
def q11EdgeS005G028082P07LogPositive : QI := ⟨((58888474325 : Rat) / 137438953472), ((471107794619 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P07LogPositive_exact : logPos q11EdgeS005G028082P07LogArgument q11EdgeS005G028082P07LogK = q11EdgeS005G028082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G028082P07LogArgument q11EdgeS005G028082P07LogK q11EdgeS005G028082P07LogDown q11EdgeS005G028082P07LogUp q11EdgeS005G028082P07LogY q11EdgeS005G028082P07LogH0 q11EdgeS005G028082P07LogP6 q11EdgeS005G028082P07LogPositive
    q11EdgeS005G028082P07LogDown_exact q11EdgeS005G028082P07LogUp_exact q11EdgeS005G028082P07LogY_exact q11EdgeS005G028082P07LogH0_exact q11EdgeS005G028082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P07LogDown = N3.frac (105478032277) (137438953472) := by simp only [q11EdgeS005G028082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P07LogUp = N3.frac (843824258217) (1099511627776) := by simp only [q11EdgeS005G028082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P07LogY = N3.frac (-31960921195) (242916985749) := by simp only [q11EdgeS005G028082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G028082P07LogH0 = N3.frac (2638610546849974781291205158952048076155548488391041903997289789397316329137232863512991639336786046203128958548812) (2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337) := by simp only [q11EdgeS005G028082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P07LogP6 = N3.frac (1136138977738964862871853155979840492215951405317234666852349220510168488949078697518020923295852555829635225510700859619140625) (42217703178252093183265411939921910237221933842405865034121119692025869563600396082368963965571548588405974744304225885373076193429546001) := by simp only [q11EdgeS005G028082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (105478032277 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G028082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (242916985749 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-31960921195 : Int) * 1 < (0 : Int) * 242916985749 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G028082P07LogY) = N3.frac (31960921195) (242916985749) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-31960921195) (242916985749))
  have hInt18 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (637247512806179257412341559035911698332865561888032925888820731823403759096845520038387764575937643155930873553324965268529413 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-31960921195 : Int) * (2638610546849974781291205158952048076155548488391041903997289789397316329137232863512991639336786046203128958548812 : Int) * (637247512806179257412341559035911698332865561888032925888820731823403759096845520038387764575937643155930873553324965268529413 : Int) = (-84332423752167899472585568431843857345858843799467462637600134452505773740041781891102916643536880887273833606601001892870340 : Int) * 242916985749 * 2623313931058864093217904681369650178998383245281279426274545773502700829023226181981434333510451429967331236668337 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogH0) = N3.frac (-84332423752167899472585568431843857345858843799467462637600134452505773740041781891102916643536880887273833606601001892870340) (637247512806179257412341559035911698332865561888032925888820731823403759096845520038387764575937643155930873553324965268529413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (637247512806179257412341559035911698332865561888032925888820731823403759096845520038387764575937643155930873553324965268529413 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (637247512806179257412341559035911698332865561888032925888820731823403759096845520038387764575937643155930873553324965268529413 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-84332423752167899472585568431843857345858843799467462637600134452505773740041781891102916643536880887273833606601001892870340 : Int) * (637247512806179257412341559035911698332865561888032925888820731823403759096845520038387764575937643155930873553324965268529413 : Int) = (-168664847504335798945171136863687714691717687598934925275200268905011547480083563782205833287073761774547667213202003785740680 : Int) * 1 * 637247512806179257412341559035911698332865561888032925888820731823403759096845520038387764575937643155930873553324965268529413 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogH0)) = N3.frac (-168664847504335798945171136863687714691717687598934925275200268905011547480083563782205833287073761774547667213202003785740680) (637247512806179257412341559035911698332865561888032925888820731823403759096845520038387764575937643155930873553324965268529413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (42217703178252093183265411939921910237221933842405865034121119692025869563600396082368963965571548588405974744304225885373076193429546001 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10255397201306975726528704117494625113268097712545926328367617430967771425720450264271577049784638395089675233588603558317648457227616193360456939749 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (31960921195 : Int) * (1136138977738964862871853155979840492215951405317234666852349220510168488949078697518020923295852555829635225510700859619140625 : Int) * (10255397201306975726528704117494625113268097712545926328367617430967771425720450264271577049784638395089675233588603558317648457227616193360456939749 : Int) = (36312048334082915263121280101883724980384033787293641162590012137345172771473732619226708821819883207210309288143563803506111229248046875 : Int) * 242916985749 * 42217703178252093183265411939921910237221933842405865034121119692025869563600396082368963965571548588405974744304225885373076193429546001 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G028082P07LogY) * q11EdgeS005G028082P07LogP6) = N3.frac (36312048334082915263121280101883724980384033787293641162590012137345172771473732619226708821819883207210309288143563803506111229248046875) (10255397201306975726528704117494625113268097712545926328367617430967771425720450264271577049784638395089675233588603558317648457227616193360456939749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (242916985749 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-31960921195 : Int) * (-31960921195 : Int) * (59008661965379869091001 : Int) = (1021500483633000228025 : Int) * 242916985749 * 242916985749 := by decide +kernel
  have hBridge37 : (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) = N3.frac (1021500483633000228025) (59008661965379869091001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G028082P07LogY ^ 2) = (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogY) := pow_two q11EdgeS005G028082P07LogY
  have hBridge39 : (q11EdgeS005G028082P07LogY ^ 2) = N3.frac (1021500483633000228025) (59008661965379869091001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 59008661965379869091001 - (1021500483633000228025 : Int) * 1) * (59008661965379869091001 : Int) = (57987161481746868862976 : Int) * 1 * 59008661965379869091001 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G028082P07LogY ^ 2)) = N3.frac (57987161481746868862976) (59008661965379869091001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10255397201306975726528704117494625113268097712545926328367617430967771425720450264271577049784638395089675233588603558317648457227616193360456939749 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (59008661965379869091001 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (10077865753345492467143441260143572151674109920604700617801582474568402736721176092625519414612426643891965167080816639626333957657313247146251649024 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (57987161481746868862976 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (36312048334082915263121280101883724980384033787293641162590012137345172771473732619226708821819883207210309288143563803506111229248046875 : Int) * 59008661965379869091001 * (10077865753345492467143441260143572151674109920604700617801582474568402736721176092625519414612426643891965167080816639626333957657313247146251649024 : Int) = (36312048334082915263121280101883724980384033787293641162590012137345172771473732619226708821819883207210309288143563803506111229248046875 : Int) * 10255397201306975726528704117494625113268097712545926328367617430967771425720450264271577049784638395089675233588603558317648457227616193360456939749 * (57987161481746868862976 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G028082P07LogY) * q11EdgeS005G028082P07LogP6) / ((1 : Rat) - (q11EdgeS005G028082P07LogY ^ 2))) = N3.frac (36312048334082915263121280101883724980384033787293641162590012137345172771473732619226708821819883207210309288143563803506111229248046875) (10077865753345492467143441260143572151674109920604700617801582474568402736721176092625519414612426643891965167080816639626333957657313247146251649024) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (10077865753345492467143441260143572151674109920604700617801582474568402736721176092625519414612426643891965167080816639626333957657313247146251649024 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5038932876672746233571720630071786075837054960302350308900791237284201368360588046312759707306213321945982583540408319813166978828656623573125824512 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (36312048334082915263121280101883724980384033787293641162590012137345172771473732619226708821819883207210309288143563803506111229248046875 : Int) * (5038932876672746233571720630071786075837054960302350308900791237284201368360588046312759707306213321945982583540408319813166978828656623573125824512 : Int) = (36312048334082915263121280101883724980384033787293641162590012137345172771473732619226708821819883207210309288143563803506111229248046875 : Int) * 1 * 10077865753345492467143441260143572151674109920604700617801582474568402736721176092625519414612426643891965167080816639626333957657313247146251649024 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G028082P07LogY) * q11EdgeS005G028082P07LogP6) / ((1 : Rat) - (q11EdgeS005G028082P07LogY ^ 2)))) = N3.frac (36312048334082915263121280101883724980384033787293641162590012137345172771473732619226708821819883207210309288143563803506111229248046875) (5038932876672746233571720630071786075837054960302350308900791237284201368360588046312759707306213321945982583540408319813166978828656623573125824512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G028082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G028082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G028082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G028082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((843824258217 : Int) * 137438953472 - (105478032277 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G028082P07LogUp - q11EdgeS005G028082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (843824258216 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (105478032277 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (843824258216 : Int) = (1 : Int) * 1099511627776 * (105478032277 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082P07LogUp - q11EdgeS005G028082P07LogDown) / q11EdgeS005G028082P07LogDown) = N3.frac (1) (843824258216) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (637247512806179257412341559035911698332865561888032925888820731823403759096845520038387764575937643155930873553324965268529413 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5038932876672746233571720630071786075837054960302350308900791237284201368360588046312759707306213321945982583540408319813166978828656623573125824512 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-168664847504335798945171136863687714691717687598934925275200268905011547480083563782205833287073761774547667213202003785740680 : Int) * 5038932876672746233571720630071786075837054960302350308900791237284201368360588046312759707306213321945982583540408319813166978828656623573125824512 - (36312048334082915263121280101883724980384033787293641162590012137345172771473732619226708821819883207210309288143563803506111229248046875 : Int) * 637247512806179257412341559035911698332865561888032925888820731823403759096845520038387764575937643155930873553324965268529413) * (55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632 : Int) = (-14670593623191628047618469899719259937330129084140465004527896343926138137448416401627210586539283745220716846497203437466712529080179327312112111145 : Int) * 637247512806179257412341559035911698332865561888032925888820731823403759096845520038387764575937643155930873553324965268529413 * 5038932876672746233571720630071786075837054960302350308900791237284201368360588046312759707306213321945982583540408319813166978828656623573125824512 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P07LogY) * q11EdgeS005G028082P07LogP6) / ((1 : Rat) - (q11EdgeS005G028082P07LogY ^ 2))))) = N3.frac (-14670593623191628047618469899719259937330129084140465004527896343926138137448416401627210586539283745220716846497203437466712529080179327312112111145) (55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G028082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (26430254766178230557102645364184211175063898355162550639108993344367129827483400587768724813636945028975395402405019530270021804387675695087616000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-14670593623191628047618469899719259937330129084140465004527896343926138137448416401627210586539283745220716846497203437466712529080179327312112111145 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632) * (26430254766178230557102645364184211175063898355162550639108993344367129827483400587768724813636945028975395402405019530270021804387675695087616000000000000000000000 : Int) = (11324572400221913933733056598127585417237144705869919460559757047832602087776738701794921416184560005239343743359845462816985768875793344586443854714130989558551747 : Int) * 55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P07LogY) * q11EdgeS005G028082P07LogP6) / ((1 : Rat) - (q11EdgeS005G028082P07LogY ^ 2))))) + ((q11EdgeS005G028082P07LogK : Rat) * L2.lo)) = N3.frac (11324572400221913933733056598127585417237144705869919460559757047832602087776738701794921416184560005239343743359845462816985768875793344586443854714130989558551747) (26430254766178230557102645364184211175063898355162550639108993344367129827483400587768724813636945028975395402405019530270021804387675695087616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (637247512806179257412341559035911698332865561888032925888820731823403759096845520038387764575937643155930873553324965268529413 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5038932876672746233571720630071786075837054960302350308900791237284201368360588046312759707306213321945982583540408319813166978828656623573125824512 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-168664847504335798945171136863687714691717687598934925275200268905011547480083563782205833287073761774547667213202003785740680 : Int) * 5038932876672746233571720630071786075837054960302350308900791237284201368360588046312759707306213321945982583540408319813166978828656623573125824512 + (36312048334082915263121280101883724980384033787293641162590012137345172771473732619226708821819883207210309288143563803506111229248046875 : Int) * 637247512806179257412341559035911698332865561888032925888820731823403759096845520038387764575937643155930873553324965268529413) * (55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632 : Int) = (-14670593622392762984268645763930591775088687134572016261207436238349157870426822600654788468916296151140679415938576633127554125403044880268655079895 : Int) * 637247512806179257412341559035911698332865561888032925888820731823403759096845520038387764575937643155930873553324965268529413 * 5038932876672746233571720630071786075837054960302350308900791237284201368360588046312759707306213321945982583540408319813166978828656623573125824512 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P07LogY) * q11EdgeS005G028082P07LogP6) / ((1 : Rat) - (q11EdgeS005G028082P07LogY ^ 2))))) = N3.frac (-14670593622392762984268645763930591775088687134572016261207436238349157870426822600654788468916296151140679415938576633127554125403044880268655079895) (55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (843824258216 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-14670593622392762984268645763930591775088687134572016261207436238349157870426822600654788468916296151140679415938576633127554125403044880268655079895 : Int) * 843824258216 + (1 : Int) * 55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632) * (55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632 : Int) = (-14670593622327076010821608617595402033100505677758812853760865868018029627822303266429402532788400436418594628277215641199196316493716807784277225943 : Int) * 55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632 * 843824258216 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P07LogY) * q11EdgeS005G028082P07LogP6) / ((1 : Rat) - (q11EdgeS005G028082P07LogY ^ 2))))) + ((q11EdgeS005G028082P07LogUp - q11EdgeS005G028082P07LogDown) / q11EdgeS005G028082P07LogDown)) = N3.frac (-14670593622327076010821608617595402033100505677758812853760865868018029627822303266429402532788400436418594628277215641199196316493716807784277225943) (55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G028082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (26430254766178230557102645364184211175063898355162550639108993344367129827483400587768724813636945028975395402405019530270021804387675695087616000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-14670593622327076010821608617595402033100505677758812853760865868018029627822303266429402532788400436418594628277215641199196316493716807784277225943 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632) * (26430254766178230557102645364184211175063898355162550639108993344367129827483400587768724813636945028975395402405019530270021804387675695087616000000000000000000000 : Int) = (11324572400634164470104425742456302702774345792540052001072432371543727634720413666131285336779180603704100983178588282988781623923690211883511364350588062226295613 : Int) * 55428261643400208569288926930789646834207604563325853397908703610126215051966468509440356780368346541405808418944491517944836767115222859304384069632 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P07LogY) * q11EdgeS005G028082P07LogP6) / ((1 : Rat) - (q11EdgeS005G028082P07LogY ^ 2))))) + ((q11EdgeS005G028082P07LogUp - q11EdgeS005G028082P07LogDown) / q11EdgeS005G028082P07LogDown)) + ((q11EdgeS005G028082P07LogK : Rat) * L2.hi)) = N3.frac (11324572400634164470104425742456302702774345792540052001072432371543727634720413666131285336779180603704100983178588282988781623923690211883511364350588062226295613) (26430254766178230557102645364184211175063898355162550639108993344367129827483400587768724813636945028975395402405019530270021804387675695087616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (26430254766178230557102645364184211175063898355162550639108993344367129827483400587768724813636945028975395402405019530270021804387675695087616000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (471107794600 : Int) * 26430254766178230557102645364184211175063898355162550639108993344367129827483400587768724813636945028975395402405019530270021804387675695087616000000000000000000000 ≤ (11324572400221913933733056598127585417237144705869919460559757047832602087776738701794921416184560005239343743359845462816985768875793344586443854714130989558551747 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (11324572400221913933733056598127585417237144705869919460559757047832602087776738701794921416184560005239343743359845462816985768875793344586443854714130989558551747 : Int) * 1099511627776 < ((471107794600 : Int)+1) * 26430254766178230557102645364184211175063898355162550639108993344367129827483400587768724813636945028975395402405019530270021804387675695087616000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P07LogY) * q11EdgeS005G028082P07LogP6) / ((1 : Rat) - (q11EdgeS005G028082P07LogY ^ 2))))) + ((q11EdgeS005G028082P07LogK : Rat) * L2.lo))) = N3.frac (471107794600) 1099511627776 := root129_rdn_cert (471107794600 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (26430254766178230557102645364184211175063898355162550639108993344367129827483400587768724813636945028975395402405019530270021804387675695087616000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((471107794619 : Int)-1) * 26430254766178230557102645364184211175063898355162550639108993344367129827483400587768724813636945028975395402405019530270021804387675695087616000000000000000000000 < (11324572400634164470104425742456302702774345792540052001072432371543727634720413666131285336779180603704100983178588282988781623923690211883511364350588062226295613 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (11324572400634164470104425742456302702774345792540052001072432371543727634720413666131285336779180603704100983178588282988781623923690211883511364350588062226295613 : Int) * 1099511627776 ≤ (471107794619 : Int) * 26430254766178230557102645364184211175063898355162550639108993344367129827483400587768724813636945028975395402405019530270021804387675695087616000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P07LogY) * q11EdgeS005G028082P07LogP6) / ((1 : Rat) - (q11EdgeS005G028082P07LogY ^ 2))))) + ((q11EdgeS005G028082P07LogUp - q11EdgeS005G028082P07LogDown) / q11EdgeS005G028082P07LogDown)) + ((q11EdgeS005G028082P07LogK : Rat) * L2.hi))) = N3.frac (471107794619) 1099511627776 := root129_rup_cert (471107794619 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G028082P07LogPositive.lo = N3.frac (58888474325) (137438953472) := by simp only [q11EdgeS005G028082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G028082P07LogPositive.hi = N3.frac (471107794619) (1099511627776) := by simp only [q11EdgeS005G028082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (471107794600 : Int) * 137438953472 = (58888474325 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P07LogY) * q11EdgeS005G028082P07LogP6) / ((1 : Rat) - (q11EdgeS005G028082P07LogY ^ 2))))) + ((q11EdgeS005G028082P07LogK : Rat) * L2.lo))) = q11EdgeS005G028082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (471107794619 : Int) * 1099511627776 = (471107794619 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G028082P07LogY * q11EdgeS005G028082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P07LogY) * q11EdgeS005G028082P07LogP6) / ((1 : Rat) - (q11EdgeS005G028082P07LogY ^ 2))))) + ((q11EdgeS005G028082P07LogUp - q11EdgeS005G028082P07LogDown) / q11EdgeS005G028082P07LogDown)) + ((q11EdgeS005G028082P07LogK : Rat) * L2.hi))) = q11EdgeS005G028082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G028082P07LogValue : QI := ⟨((58888474325 : Rat) / 137438953472), ((471107794619 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P07LogValue_exact : logI q11EdgeS005G028082P07LogArgument = q11EdgeS005G028082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G028082P07LogArgument q11EdgeS005G028082P07LogK q11EdgeS005G028082P07LogPositive q11EdgeS005G028082P07LogValue q11EdgeS005G028082P07LogK_exact q11EdgeS005G028082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P07LogArgument = N3.frac (6227283229537984591916580697498765578344489) (4057106828619919737191848466886099187890625) := by simp only [q11EdgeS005G028082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4057106828619919737191848466886099187890625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4057106828619919737191848466886099187890625 < (6227283229537984591916580697498765578344489 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G028082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P07LogPositive.lo = N3.frac (58888474325) (137438953472) := by simp only [q11EdgeS005G028082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G028082P07LogPositive.hi = N3.frac (471107794619) (1099511627776) := by simp only [q11EdgeS005G028082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G028082P07LogValue.lo = N3.frac (58888474325) (137438953472) := by simp only [q11EdgeS005G028082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G028082P07LogValue.hi = N3.frac (471107794619) (1099511627776) := by simp only [q11EdgeS005G028082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (58888474325 : Int) * 137438953472 = (58888474325 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082P07LogPositive.lo = q11EdgeS005G028082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (471107794619 : Int) * 1099511627776 = (471107794619 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G028082P07LogPositive.hi = q11EdgeS005G028082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G028082P07AtanMagnitude : Rat := ((2169072387502400666317 : Rat) / 1233859071090625000000)
def q11EdgeS005G028082P07AtanReduced : Rat := ((1233859071090625000000 : Rat) / 2169072387502400666317)
def q11EdgeS005G028082P07AtanRatio : Rat := ((298645754678849333683 : Rat) / 5572003846095426332634)
def q11EdgeS005G028082P07AtanDown : Rat := ((7366391179 : Rat) / 137438953472)
def q11EdgeS005G028082P07AtanUp : Rat := ((58931129433 : Rat) / 1099511627776)
def q11EdgeS005G028082P07AtanIndex : Nat := 2
theorem q11EdgeS005G028082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G028082P07AtanArgument = q11EdgeS005G028082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G028082P07AtanArgument = N3.frac (-2169072387502400666317) (1233859071090625000000) := by simp only [q11EdgeS005G028082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1233859071090625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2169072387502400666317 : Int) * 1 < (0 : Int) * 1233859071090625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G028082P07AtanArgument) = N3.frac (2169072387502400666317) (1233859071090625000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2169072387502400666317) (1233859071090625000000))
  have hBridge8 : q11EdgeS005G028082P07AtanMagnitude = N3.frac (2169072387502400666317) (1233859071090625000000) := by simp only [q11EdgeS005G028082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1233859071090625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1233859071090625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2169072387502400666317 : Int) * 1233859071090625000000 = (2169072387502400666317 : Int) * 1233859071090625000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G028082P07AtanArgument) = q11EdgeS005G028082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G028082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082P07AtanMagnitude = q11EdgeS005G028082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G028082P07AtanMagnitude = N3.frac (2169072387502400666317) (1233859071090625000000) := by simp only [q11EdgeS005G028082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1233859071090625000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1233859071090625000000 < (2169072387502400666317 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G028082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1233859071090625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2169072387502400666317 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2169072387502400666317 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1233859071090625000000 * (2169072387502400666317 : Int) = (1233859071090625000000 : Int) * 1 * (2169072387502400666317 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G028082P07AtanMagnitude) = N3.frac (1233859071090625000000) (2169072387502400666317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G028082P07AtanReduced = N3.frac (1233859071090625000000) (2169072387502400666317) := by simp only [q11EdgeS005G028082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2169072387502400666317 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2169072387502400666317 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1233859071090625000000 : Int) * 2169072387502400666317 = (1233859071090625000000 : Int) * 2169072387502400666317 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G028082P07AtanMagnitude) = q11EdgeS005G028082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G028082P07AtanIndex_exact : atIdx q11EdgeS005G028082P07AtanReduced = q11EdgeS005G028082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G028082P07AtanReduced = N3.frac (1233859071090625000000) (2169072387502400666317) := by simp only [q11EdgeS005G028082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2169072387502400666317 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2169072387502400666317 ≤ (1233859071090625000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2169072387502400666317 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2169072387502400666317 ≤ (1233859071090625000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2169072387502400666317 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (1233859071090625000000 : Int) * 8 < (5 : Int) * 2169072387502400666317 := by decide +kernel
  have hBridge37 : q11EdgeS005G028082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G028082P07AtanIndex]
theorem q11EdgeS005G028082P07AtanRatio_exact : (q11EdgeS005G028082P07AtanReduced - (q11EdgeS005G028082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082P07AtanReduced * ((q11EdgeS005G028082P07AtanIndex : Rat) / 4)) = q11EdgeS005G028082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G028082P07AtanReduced = N3.frac (1233859071090625000000) (2169072387502400666317) := by simp only [q11EdgeS005G028082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G028082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G028082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G028082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G028082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2169072387502400666317 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4338144775004801332634 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1233859071090625000000 : Int) * 2 - (1 : Int) * 2169072387502400666317) * (4338144775004801332634 : Int) = (298645754678849333683 : Int) * 2169072387502400666317 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082P07AtanReduced - ((q11EdgeS005G028082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (298645754678849333683) (4338144775004801332634) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2169072387502400666317 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2169072387502400666317 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1233859071090625000000 : Int) * (1 : Int) * (2169072387502400666317 : Int) = (616929535545312500000 : Int) * 2169072387502400666317 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P07AtanReduced * ((q11EdgeS005G028082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (616929535545312500000) (2169072387502400666317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2169072387502400666317 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2169072387502400666317 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2169072387502400666317 + (616929535545312500000 : Int) * 1) * (2169072387502400666317 : Int) = (2786001923047713166317 : Int) * 1 * 2169072387502400666317 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G028082P07AtanReduced * ((q11EdgeS005G028082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2786001923047713166317) (2169072387502400666317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4338144775004801332634 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2169072387502400666317 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5572003846095426332634 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2786001923047713166317 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (298645754678849333683 : Int) * 2169072387502400666317 * (5572003846095426332634 : Int) = (298645754678849333683 : Int) * 4338144775004801332634 * (2786001923047713166317 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G028082P07AtanReduced - ((q11EdgeS005G028082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P07AtanReduced * ((q11EdgeS005G028082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (298645754678849333683) (5572003846095426332634) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G028082P07AtanRatio = N3.frac (298645754678849333683) (5572003846095426332634) := by simp only [q11EdgeS005G028082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (5572003846095426332634 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (5572003846095426332634 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (298645754678849333683 : Int) * 5572003846095426332634 = (298645754678849333683 : Int) * 5572003846095426332634 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082P07AtanReduced - ((q11EdgeS005G028082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P07AtanReduced * ((q11EdgeS005G028082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082P07AtanDown_exact : rdn q11EdgeS005G028082P07AtanRatio = q11EdgeS005G028082P07AtanDown := by
  have hBridge1 : q11EdgeS005G028082P07AtanRatio = N3.frac (298645754678849333683) (5572003846095426332634) := by simp only [q11EdgeS005G028082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5572003846095426332634 : Nat) := by decide +kernel
  have hInt3 : (58931129432 : Int) * 5572003846095426332634 ≤ (298645754678849333683 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (298645754678849333683 : Int) * 1099511627776 < ((58931129432 : Int)+1) * 5572003846095426332634 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G028082P07AtanRatio) = N3.frac (58931129432) 1099511627776 := root129_rdn_cert (58931129432 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P07AtanDown = N3.frac (7366391179) (137438953472) := by simp only [q11EdgeS005G028082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (58931129432 : Int) * 137438953472 = (7366391179 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G028082P07AtanRatio) = q11EdgeS005G028082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G028082P07AtanUp_exact : rup q11EdgeS005G028082P07AtanRatio = q11EdgeS005G028082P07AtanUp := by
  have hBridge1 : q11EdgeS005G028082P07AtanRatio = N3.frac (298645754678849333683) (5572003846095426332634) := by simp only [q11EdgeS005G028082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (5572003846095426332634 : Nat) := by decide +kernel
  have hInt3 : ((58931129433 : Int)-1) * 5572003846095426332634 < (298645754678849333683 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (298645754678849333683 : Int) * 1099511627776 ≤ (58931129433 : Int) * 5572003846095426332634 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G028082P07AtanRatio) = N3.frac (58931129433) 1099511627776 := root129_rup_cert (58931129433 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P07AtanUp = N3.frac (58931129433) (1099511627776) := by simp only [q11EdgeS005G028082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (58931129433 : Int) * 1099511627776 = (58931129433 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G028082P07AtanRatio) = q11EdgeS005G028082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G028082P07AtanH0 : Rat := ((1189291310774293506283237515962580432323574492432649893447312094728929143048458438388567440153556530497619691098331 : Rat) / (495 * 2 ^ 370))
def q11EdgeS005G028082P07AtanH1 : Rat := ((20970799698857921813867001632706259835001346619714912174140435485351100037590352440179966989 : Rat) / (495 * 2 ^ 296))
def q11EdgeS005G028082P07AtanH2 : Rat := ((665892566082717814129433041213626933068065267571706795014641729688011 : Rat) / (495 * 2 ^ 222))
def q11EdgeS005G028082P07AtanH3 : Rat := ((35245639925499953917588935779177234982984511759 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G028082P07AtanH4 : Rat := ((207295751775245948312255 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G028082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P07AtanP1 : Rat := ((54263719002049010041 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G028082P07AtanP2 : Rat := ((2944551199933334810190203400148118821681 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G028082P07AtanP3 : Rat := ((159782298900328713847981535415176634005044727991885457498921 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G028082P07AtanP4 : Rat := ((8670381769028841870699115547832823116663885729048025438217379016136167875665761 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G028082P07AtanP5 : Rat := ((470487159955069677471094579447795084026681983004593406165175725342240314086719501825659783848906201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G028082P07AtanP6 : Rat := ((25530383041873986518621617759571231889754463990605142396490166383947343599829197243886271504369079276977817432716164241 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G028082P07AtanH6_exact : hsum (-q11EdgeS005G028082P07AtanDown ^ 2) 6 0 = q11EdgeS005G028082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G028082P07AtanDown = N3.frac (7366391179) (137438953472) := by simp only [q11EdgeS005G028082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7366391179 : Int) * (7366391179 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54263719002049010041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P07AtanDown ^ 2) = (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) := pow_two q11EdgeS005G028082P07AtanDown
  have hBridge8 : (q11EdgeS005G028082P07AtanDown ^ 2) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P07AtanDown ^ 2)) = N3.frac (-54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G028082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G028082P07AtanH5_exact : hsum (-q11EdgeS005G028082P07AtanDown ^ 2) 5 1 = q11EdgeS005G028082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G028082P07AtanDown = N3.frac (7366391179) (137438953472) := by simp only [q11EdgeS005G028082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7366391179 : Int) * (7366391179 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54263719002049010041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P07AtanDown ^ 2) = (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) := pow_two q11EdgeS005G028082P07AtanDown
  have hBridge8 : (q11EdgeS005G028082P07AtanDown ^ 2) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P07AtanDown ^ 2)) = N3.frac (-54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-54263719002049010041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH6)) = q11EdgeS005G028082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P07AtanDown ^ 2) 5 0 q11EdgeS005G028082P07AtanH6 q11EdgeS005G028082P07AtanH5 q11EdgeS005G028082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_be91daf852308c25 : q11EdgeS005G028082P07AtanH4 = N3.frac (207295751775245948312255) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P07AtanH4_exact : hsum (-q11EdgeS005G028082P07AtanDown ^ 2) 4 2 = q11EdgeS005G028082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G028082P07AtanDown = N3.frac (7366391179) (137438953472) := by simp only [q11EdgeS005G028082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7366391179 : Int) * (7366391179 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54263719002049010041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P07AtanDown ^ 2) = (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) := pow_two q11EdgeS005G028082P07AtanDown
  have hBridge8 : (q11EdgeS005G028082P07AtanDown ^ 2) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P07AtanDown ^ 2)) = N3.frac (-54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P07AtanH4 = N3.frac (207295751775245948312255) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_be91daf852308c25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-54263719002049010041 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-54263719002049010041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH5) = N3.frac (-54263719002049010041) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-54263719002049010041 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207295751775245948312255 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH5)) = N3.frac (207295751775245948312255) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207295751775245948312255 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207295751775245948312255 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH5)) = q11EdgeS005G028082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P07AtanDown ^ 2) 4 1 q11EdgeS005G028082P07AtanH5 q11EdgeS005G028082P07AtanH4 q11EdgeS005G028082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c7c5028dca2d25ee : q11EdgeS005G028082P07AtanH3 = N3.frac (35245639925499953917588935779177234982984511759) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P07AtanH3_exact : hsum (-q11EdgeS005G028082P07AtanDown ^ 2) 3 3 = q11EdgeS005G028082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G028082P07AtanDown = N3.frac (7366391179) (137438953472) := by simp only [q11EdgeS005G028082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7366391179 : Int) * (7366391179 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54263719002049010041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P07AtanDown ^ 2) = (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) := pow_two q11EdgeS005G028082P07AtanDown
  have hBridge8 : (q11EdgeS005G028082P07AtanDown ^ 2) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P07AtanDown ^ 2)) = N3.frac (-54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P07AtanH3 = N3.frac (35245639925499953917588935779177234982984511759) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c7c5028dca2d25ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P07AtanH4 = N3.frac (207295751775245948312255) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_be91daf852308c25
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-54263719002049010041 : Int) * (207295751775245948312255 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-11248638424650448371948852099681377498352455 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH4) = N3.frac (-11248638424650448371948852099681377498352455) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-11248638424650448371948852099681377498352455 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35245639925499953917588935779177234982984511759 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH4)) = N3.frac (35245639925499953917588935779177234982984511759) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35245639925499953917588935779177234982984511759 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35245639925499953917588935779177234982984511759 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH4)) = q11EdgeS005G028082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P07AtanDown ^ 2) 3 2 q11EdgeS005G028082P07AtanH4 q11EdgeS005G028082P07AtanH3 q11EdgeS005G028082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_747d18fb90e7d516 : q11EdgeS005G028082P07AtanH2 = N3.frac (665892566082717814129433041213626933068065267571706795014641729688011) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P07AtanH2_exact : hsum (-q11EdgeS005G028082P07AtanDown ^ 2) 2 4 = q11EdgeS005G028082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G028082P07AtanDown = N3.frac (7366391179) (137438953472) := by simp only [q11EdgeS005G028082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7366391179 : Int) * (7366391179 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54263719002049010041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P07AtanDown ^ 2) = (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) := pow_two q11EdgeS005G028082P07AtanDown
  have hBridge8 : (q11EdgeS005G028082P07AtanDown ^ 2) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P07AtanDown ^ 2)) = N3.frac (-54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P07AtanH2 = N3.frac (665892566082717814129433041213626933068065267571706795014641729688011) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_747d18fb90e7d516
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P07AtanH3 = N3.frac (35245639925499953917588935779177234982984511759) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c7c5028dca2d25ee
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-54263719002049010041 : Int) * (35245639925499953917588935779177234982984511759 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-273222785852104157715116438021785220890811377234474778534524796017 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH3) = N3.frac (-273222785852104157715116438021785220890811377234474778534524796017) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-273222785852104157715116438021785220890811377234474778534524796017 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (665892566082717814129433041213626933068065267571706795014641729688011 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH3)) = N3.frac (665892566082717814129433041213626933068065267571706795014641729688011) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (665892566082717814129433041213626933068065267571706795014641729688011 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (665892566082717814129433041213626933068065267571706795014641729688011 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH3)) = q11EdgeS005G028082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P07AtanDown ^ 2) 2 3 q11EdgeS005G028082P07AtanH3 q11EdgeS005G028082P07AtanH2 q11EdgeS005G028082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_01901044e8df5594 : q11EdgeS005G028082P07AtanH1 = N3.frac (20970799698857921813867001632706259835001346619714912174140435485351100037590352440179966989) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P07AtanH1_exact : hsum (-q11EdgeS005G028082P07AtanDown ^ 2) 1 5 = q11EdgeS005G028082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G028082P07AtanDown = N3.frac (7366391179) (137438953472) := by simp only [q11EdgeS005G028082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7366391179 : Int) * (7366391179 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54263719002049010041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P07AtanDown ^ 2) = (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) := pow_two q11EdgeS005G028082P07AtanDown
  have hBridge8 : (q11EdgeS005G028082P07AtanDown ^ 2) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P07AtanDown ^ 2)) = N3.frac (-54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P07AtanH1 = N3.frac (20970799698857921813867001632706259835001346619714912174140435485351100037590352440179966989) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_01901044e8df5594
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P07AtanH2 = N3.frac (665892566082717814129433041213626933068065267571706795014641729688011) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_747d18fb90e7d516
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-54263719002049010041 : Int) * (665892566082717814129433041213626933068065267571706795014641729688011 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-36133807091465950776344529015452450841921189965055410544762898615957116219057342336318451 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH2) = N3.frac (-36133807091465950776344529015452450841921189965055410544762898615957116219057342336318451) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-36133807091465950776344529015452450841921189965055410544762898615957116219057342336318451 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (20970799698857921813867001632706259835001346619714912174140435485351100037590352440179966989 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH2)) = N3.frac (20970799698857921813867001632706259835001346619714912174140435485351100037590352440179966989) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (20970799698857921813867001632706259835001346619714912174140435485351100037590352440179966989 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (20970799698857921813867001632706259835001346619714912174140435485351100037590352440179966989 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH2)) = q11EdgeS005G028082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P07AtanDown ^ 2) 1 4 q11EdgeS005G028082P07AtanH2 q11EdgeS005G028082P07AtanH1 q11EdgeS005G028082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_826962b06d643991 : q11EdgeS005G028082P07AtanH0 = N3.frac (1189291310774293506283237515962580432323574492432649893447312094728929143048458438388567440153556530497619691098331) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P07AtanH0_exact : hsum (-q11EdgeS005G028082P07AtanDown ^ 2) 0 6 = q11EdgeS005G028082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G028082P07AtanDown = N3.frac (7366391179) (137438953472) := by simp only [q11EdgeS005G028082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7366391179 : Int) * (7366391179 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54263719002049010041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P07AtanDown ^ 2) = (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) := pow_two q11EdgeS005G028082P07AtanDown
  have hBridge8 : (q11EdgeS005G028082P07AtanDown ^ 2) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P07AtanDown ^ 2)) = N3.frac (-54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P07AtanH0 = N3.frac (1189291310774293506283237515962580432323574492432649893447312094728929143048458438388567440153556530497619691098331) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_826962b06d643991
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P07AtanH1 = N3.frac (20970799698857921813867001632706259835001346619714912174140435485351100037590352440179966989) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_01901044e8df5594
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-54263719002049010041 : Int) * (20970799698857921813867001632706259835001346619714912174140435485351100037590352440179966989 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-1137953582107080269382408937998720112611477957999282616799552921316967601634289434312308147715029695207509536549 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH1) = N3.frac (-1137953582107080269382408937998720112611477957999282616799552921316967601634289434312308147715029695207509536549) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-1137953582107080269382408937998720112611477957999282616799552921316967601634289434312308147715029695207509536549 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1189291310774293506283237515962580432323574492432649893447312094728929143048458438388567440153556530497619691098331 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH1)) = N3.frac (1189291310774293506283237515962580432323574492432649893447312094728929143048458438388567440153556530497619691098331) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1189291310774293506283237515962580432323574492432649893447312094728929143048458438388567440153556530497619691098331 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1189291310774293506283237515962580432323574492432649893447312094728929143048458438388567440153556530497619691098331 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P07AtanDown ^ 2)) * q11EdgeS005G028082P07AtanH1)) = q11EdgeS005G028082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P07AtanDown ^ 2) 0 5 q11EdgeS005G028082P07AtanH1 q11EdgeS005G028082P07AtanH0 q11EdgeS005G028082P07AtanH1_exact hBridge33
theorem q11EdgeS005G028082P07AtanP0_exact : (q11EdgeS005G028082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G028082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fd0ce2a1796cb9c0 : q11EdgeS005G028082P07AtanP1 = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P07AtanP1_exact : (q11EdgeS005G028082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G028082P07AtanP1 = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fd0ce2a1796cb9c0
  have hBridge2 : q11EdgeS005G028082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P07AtanDown = N3.frac (7366391179) (137438953472) := by simp only [q11EdgeS005G028082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7366391179 : Int) * (7366391179 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54263719002049010041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P07AtanDown ^ 2) = (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) := pow_two q11EdgeS005G028082P07AtanDown
  have hBridge10 : (q11EdgeS005G028082P07AtanDown ^ 2) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (54263719002049010041 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54263719002049010041 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P07AtanP0 * (q11EdgeS005G028082P07AtanDown ^ 2)) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54263719002049010041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (54263719002049010041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P07AtanP0 * (q11EdgeS005G028082P07AtanDown ^ 2)) = q11EdgeS005G028082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P07AtanDown ^ 2) 0 q11EdgeS005G028082P07AtanP0 q11EdgeS005G028082P07AtanP1 q11EdgeS005G028082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c94d5129a58ad39c : q11EdgeS005G028082P07AtanP2 = N3.frac (2944551199933334810190203400148118821681) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P07AtanP2_exact : (q11EdgeS005G028082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G028082P07AtanP2 = N3.frac (2944551199933334810190203400148118821681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c94d5129a58ad39c
  have hBridge2 : q11EdgeS005G028082P07AtanP1 = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fd0ce2a1796cb9c0
  have hBridge3 : q11EdgeS005G028082P07AtanDown = N3.frac (7366391179) (137438953472) := by simp only [q11EdgeS005G028082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7366391179 : Int) * (7366391179 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54263719002049010041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P07AtanDown ^ 2) = (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) := pow_two q11EdgeS005G028082P07AtanDown
  have hBridge10 : (q11EdgeS005G028082P07AtanDown ^ 2) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (54263719002049010041 : Int) * (54263719002049010041 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (2944551199933334810190203400148118821681 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P07AtanP1 * (q11EdgeS005G028082P07AtanDown ^ 2)) = N3.frac (2944551199933334810190203400148118821681) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2944551199933334810190203400148118821681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (2944551199933334810190203400148118821681 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P07AtanP1 * (q11EdgeS005G028082P07AtanDown ^ 2)) = q11EdgeS005G028082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P07AtanDown ^ 2) 1 q11EdgeS005G028082P07AtanP1 q11EdgeS005G028082P07AtanP2 q11EdgeS005G028082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e405decb97c84383 : q11EdgeS005G028082P07AtanP3 = N3.frac (159782298900328713847981535415176634005044727991885457498921) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P07AtanP3_exact : (q11EdgeS005G028082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G028082P07AtanP3 = N3.frac (159782298900328713847981535415176634005044727991885457498921) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e405decb97c84383
  have hBridge2 : q11EdgeS005G028082P07AtanP2 = N3.frac (2944551199933334810190203400148118821681) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c94d5129a58ad39c
  have hBridge3 : q11EdgeS005G028082P07AtanDown = N3.frac (7366391179) (137438953472) := by simp only [q11EdgeS005G028082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7366391179 : Int) * (7366391179 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54263719002049010041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P07AtanDown ^ 2) = (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) := pow_two q11EdgeS005G028082P07AtanDown
  have hBridge10 : (q11EdgeS005G028082P07AtanDown ^ 2) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2944551199933334810190203400148118821681 : Int) * (54263719002049010041 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (159782298900328713847981535415176634005044727991885457498921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P07AtanP2 * (q11EdgeS005G028082P07AtanDown ^ 2)) = N3.frac (159782298900328713847981535415176634005044727991885457498921) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159782298900328713847981535415176634005044727991885457498921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (159782298900328713847981535415176634005044727991885457498921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P07AtanP2 * (q11EdgeS005G028082P07AtanDown ^ 2)) = q11EdgeS005G028082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P07AtanDown ^ 2) 2 q11EdgeS005G028082P07AtanP2 q11EdgeS005G028082P07AtanP3 q11EdgeS005G028082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bdeedf94e50a8a6f : q11EdgeS005G028082P07AtanP4 = N3.frac (8670381769028841870699115547832823116663885729048025438217379016136167875665761) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P07AtanP4_exact : (q11EdgeS005G028082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G028082P07AtanP4 = N3.frac (8670381769028841870699115547832823116663885729048025438217379016136167875665761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bdeedf94e50a8a6f
  have hBridge2 : q11EdgeS005G028082P07AtanP3 = N3.frac (159782298900328713847981535415176634005044727991885457498921) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_e405decb97c84383
  have hBridge3 : q11EdgeS005G028082P07AtanDown = N3.frac (7366391179) (137438953472) := by simp only [q11EdgeS005G028082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7366391179 : Int) * (7366391179 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54263719002049010041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P07AtanDown ^ 2) = (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) := pow_two q11EdgeS005G028082P07AtanDown
  have hBridge10 : (q11EdgeS005G028082P07AtanDown ^ 2) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159782298900328713847981535415176634005044727991885457498921 : Int) * (54263719002049010041 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (8670381769028841870699115547832823116663885729048025438217379016136167875665761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P07AtanP3 * (q11EdgeS005G028082P07AtanDown ^ 2)) = N3.frac (8670381769028841870699115547832823116663885729048025438217379016136167875665761) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8670381769028841870699115547832823116663885729048025438217379016136167875665761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (8670381769028841870699115547832823116663885729048025438217379016136167875665761 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P07AtanP3 * (q11EdgeS005G028082P07AtanDown ^ 2)) = q11EdgeS005G028082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P07AtanDown ^ 2) 3 q11EdgeS005G028082P07AtanP3 q11EdgeS005G028082P07AtanP4 q11EdgeS005G028082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1a0d4c1b651c0570 : q11EdgeS005G028082P07AtanP5 = N3.frac (470487159955069677471094579447795084026681983004593406165175725342240314086719501825659783848906201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P07AtanP5_exact : (q11EdgeS005G028082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G028082P07AtanP5 = N3.frac (470487159955069677471094579447795084026681983004593406165175725342240314086719501825659783848906201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1a0d4c1b651c0570
  have hBridge2 : q11EdgeS005G028082P07AtanP4 = N3.frac (8670381769028841870699115547832823116663885729048025438217379016136167875665761) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bdeedf94e50a8a6f
  have hBridge3 : q11EdgeS005G028082P07AtanDown = N3.frac (7366391179) (137438953472) := by simp only [q11EdgeS005G028082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7366391179 : Int) * (7366391179 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54263719002049010041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P07AtanDown ^ 2) = (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) := pow_two q11EdgeS005G028082P07AtanDown
  have hBridge10 : (q11EdgeS005G028082P07AtanDown ^ 2) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8670381769028841870699115547832823116663885729048025438217379016136167875665761 : Int) * (54263719002049010041 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (470487159955069677471094579447795084026681983004593406165175725342240314086719501825659783848906201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P07AtanP4 * (q11EdgeS005G028082P07AtanDown ^ 2)) = N3.frac (470487159955069677471094579447795084026681983004593406165175725342240314086719501825659783848906201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (470487159955069677471094579447795084026681983004593406165175725342240314086719501825659783848906201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (470487159955069677471094579447795084026681983004593406165175725342240314086719501825659783848906201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P07AtanP4 * (q11EdgeS005G028082P07AtanDown ^ 2)) = q11EdgeS005G028082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P07AtanDown ^ 2) 4 q11EdgeS005G028082P07AtanP4 q11EdgeS005G028082P07AtanP5 q11EdgeS005G028082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_44b0fc5b1a0de6b9 : q11EdgeS005G028082P07AtanP6 = N3.frac (25530383041873986518621617759571231889754463990605142396490166383947343599829197243886271504369079276977817432716164241) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P07AtanP6_exact : (q11EdgeS005G028082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G028082P07AtanP6 = N3.frac (25530383041873986518621617759571231889754463990605142396490166383947343599829197243886271504369079276977817432716164241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_44b0fc5b1a0de6b9
  have hBridge2 : q11EdgeS005G028082P07AtanP5 = N3.frac (470487159955069677471094579447795084026681983004593406165175725342240314086719501825659783848906201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1a0d4c1b651c0570
  have hBridge3 : q11EdgeS005G028082P07AtanDown = N3.frac (7366391179) (137438953472) := by simp only [q11EdgeS005G028082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7366391179 : Int) * (7366391179 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (54263719002049010041 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P07AtanDown ^ 2) = (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanDown) := pow_two q11EdgeS005G028082P07AtanDown
  have hBridge10 : (q11EdgeS005G028082P07AtanDown ^ 2) = N3.frac (54263719002049010041) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (470487159955069677471094579447795084026681983004593406165175725342240314086719501825659783848906201 : Int) * (54263719002049010041 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (25530383041873986518621617759571231889754463990605142396490166383947343599829197243886271504369079276977817432716164241 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P07AtanP5 * (q11EdgeS005G028082P07AtanDown ^ 2)) = N3.frac (25530383041873986518621617759571231889754463990605142396490166383947343599829197243886271504369079276977817432716164241) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25530383041873986518621617759571231889754463990605142396490166383947343599829197243886271504369079276977817432716164241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (25530383041873986518621617759571231889754463990605142396490166383947343599829197243886271504369079276977817432716164241 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P07AtanP5 * (q11EdgeS005G028082P07AtanDown ^ 2)) = q11EdgeS005G028082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P07AtanDown ^ 2) 5 q11EdgeS005G028082P07AtanP5 q11EdgeS005G028082P07AtanP6 q11EdgeS005G028082P07AtanP5_exact hBridge19
def q11EdgeS005G028082P07AtanSeries : QI := ⟨((2151325152420937294574628635578651432317862745088261797291031919923323767216318090410502324825241428285310967831047582330475562963416219917568241003 : Rat) / (6435 * 2 ^ 481)), ((2151325152457478161939204111905456904576794607832918949837236937573697720480329899714034431557475925361221358927654820231071779150572143728085635733 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS005G028082P07AtanShifted : QI := ⟨((1981663756950601870747983554765540173061823540044458009104591966478878871870152324171754844818056696228595635875350389744847704399033550174553984171283418898686843 : Rat) / (613689422607421875 * 2 ^ 481)), ((396332751390817335884459083926919609400969692656491684273715128596726246861967803842184652759747144005829195127093286177451275895498246500501880554978738074931841 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS005G028082P07AtanPositive : QI := ⟨((807389877734696281233921197383598432948161778281077384161720050938638628422374967693586141659594243577177927549647961154537826607647911467808480764528396545174911 : Rat) / (122737884521484375 * 2 ^ 481)), ((4036949388676966214863075692440739814159279159733985463467988965309015269028126584619454614281314036933970122937217055672892652078190018081087223407674888437177477 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS005G028082P07AtanValue : QI := ⟨((-289612023207 : Rat) / 274877906944), ((-579224046413 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5105f4a79caede7c : q11EdgeS005G028082P07AtanSeries.lo = N3.frac (2151325152420937294574628635578651432317862745088261797291031919923323767216318090410502324825241428285310967831047582330475562963416219917568241003) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1cb51cdf1580a502 : q11EdgeS005G028082P07AtanSeries.hi = N3.frac (2151325152457478161939204111905456904576794607832918949837236937573697720480329899714034431557475925361221358927654820231071779150572143728085635733) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P07AtanSeries_exact : atser q11EdgeS005G028082P07AtanRatio = q11EdgeS005G028082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G028082P07AtanRatio q11EdgeS005G028082P07AtanDown q11EdgeS005G028082P07AtanUp q11EdgeS005G028082P07AtanH0 q11EdgeS005G028082P07AtanP6 q11EdgeS005G028082P07AtanSeries
    q11EdgeS005G028082P07AtanDown_exact q11EdgeS005G028082P07AtanUp_exact q11EdgeS005G028082P07AtanH0_exact q11EdgeS005G028082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P07AtanDown = N3.frac (7366391179) (137438953472) := by simp only [q11EdgeS005G028082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P07AtanUp = N3.frac (58931129433) (1099511627776) := by simp only [q11EdgeS005G028082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P07AtanH0 = N3.frac (1189291310774293506283237515962580432323574492432649893447312094728929143048458438388567440153556530497619691098331) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_826962b06d643991
  have hBridge7 : q11EdgeS005G028082P07AtanP6 = N3.frac (25530383041873986518621617759571231889754463990605142396490166383947343599829197243886271504369079276977817432716164241) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_44b0fc5b1a0de6b9
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 137438953472 ≤ (7366391179 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G028082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (7366391179 : Int) * (1189291310774293506283237515962580432323574492432649893447312094728929143048458438388567440153556530497619691098331 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (8760785020949103344641821913148624190746385614805274426685569715871196035468193410093658165593769231735510173003450300022249 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanH0) = N3.frac (8760785020949103344641821913148624190746385614805274426685569715871196035468193410093658165593769231735510173003450300022249) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7366391179 : Int) * (25530383041873986518621617759571231889754463990605142396490166383947343599829197243886271504369079276977817432716164241 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (188066788436151721920339204302815265414850784016266859821544082210952039094263904484014942088983445546281092115032778275617630139 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanP6) = N3.frac (188066788436151721920339204302815265414850784016266859821544082210952039094263904484014942088983445546281092115032778275617630139) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (188066788436151721920339204302815265414850784016266859821544082210952039094263904484014942088983445546281092115032778275617630139 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (188066788436151721920339204302815265414850784016266859821544082210952039094263904484014942088983445546281092115032778275617630139 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanP6) / (13 : Rat)) = N3.frac (188066788436151721920339204302815265414850784016266859821544082210952039094263904484014942088983445546281092115032778275617630139) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((8760785020949103344641821913148624190746385614805274426685569715871196035468193410093658165593769231735510173003450300022249 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (188066788436151721920339204302815265414850784016266859821544082210952039094263904484014942088983445546281092115032778275617630139 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2151325152420937294574628635578651432317862745088261797291031919923323767216318090410502324825241428285310967831047582330475562963416219917568241003 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanH0) - ((q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanP6) / (13 : Rat))) = N3.frac (2151325152420937294574628635578651432317862745088261797291031919923323767216318090410502324825241428285310967831047582330475562963416219917568241003) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((8760785020949103344641821913148624190746385614805274426685569715871196035468193410093658165593769231735510173003450300022249 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (188066788436151721920339204302815265414850784016266859821544082210952039094263904484014942088983445546281092115032778275617630139 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2151325152420937480760749187368856133453675004875374557993308096027514990544959479253021028146506867460103635924658673148756756845866712779022078613 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanH0) + ((q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanP6) / (13 : Rat))) = N3.frac (2151325152420937480760749187368856133453675004875374557993308096027514990544959479253021028146506867460103635924658673148756756845866712779022078613) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((58931129433 : Int) * 137438953472 - (7366391179 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G028082P07AtanUp - q11EdgeS005G028082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2151325152420937480760749187368856133453675004875374557993308096027514990544959479253021028146506867460103635924658673148756756845866712779022078613 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2151325152457478161939204111905456904576794607832918949837236937573697720480329899714034431557475925361221358927654820231071779150572143728085635733 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanH0) + ((q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P07AtanUp - q11EdgeS005G028082P07AtanDown)) = N3.frac (2151325152457478161939204111905456904576794607832918949837236937573697720480329899714034431557475925361221358927654820231071779150572143728085635733) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G028082P07AtanSeries.lo = N3.frac (2151325152420937294574628635578651432317862745088261797291031919923323767216318090410502324825241428285310967831047582330475562963416219917568241003) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5105f4a79caede7c
  have hBridge52 : q11EdgeS005G028082P07AtanSeries.hi = N3.frac (2151325152457478161939204111905456904576794607832918949837236937573697720480329899714034431557475925361221358927654820231071779150572143728085635733) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1cb51cdf1580a502
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2151325152420937294574628635578651432317862745088261797291031919923323767216318090410502324825241428285310967831047582330475562963416219917568241003 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (2151325152420937294574628635578651432317862745088261797291031919923323767216318090410502324825241428285310967831047582330475562963416219917568241003 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanH0) - ((q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanP6) / (13 : Rat))) = q11EdgeS005G028082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2151325152457478161939204111905456904576794607832918949837236937573697720480329899714034431557475925361221358927654820231071779150572143728085635733 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (2151325152457478161939204111905456904576794607832918949837236937573697720480329899714034431557475925361221358927654820231071779150572143728085635733 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanH0) + ((q11EdgeS005G028082P07AtanDown * q11EdgeS005G028082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P07AtanUp - q11EdgeS005G028082P07AtanDown)) = q11EdgeS005G028082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_332b59b050aad3a9 : q11EdgeS005G028082P07AtanShifted.lo = N3.frac (1981663756950601870747983554765540173061823540044458009104591966478878871870152324171754844818056696228595635875350389744847704399033550174553984171283418898686843) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_654124efbe550036 : q11EdgeS005G028082P07AtanShifted.hi = N3.frac (396332751390817335884459083926919609400969692656491684273715128596726246861967803842184652759747144005829195127093286177451275895498246500501880554978738074931841) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P07AtanShifted_exact : atanS q11EdgeS005G028082P07AtanReduced = q11EdgeS005G028082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G028082P07AtanReduced q11EdgeS005G028082P07AtanRatio q11EdgeS005G028082P07AtanIndex q11EdgeS005G028082P07AtanSeries q11EdgeS005G028082P07AtanShifted
    q11EdgeS005G028082P07AtanIndex_exact q11EdgeS005G028082P07AtanRatio_exact q11EdgeS005G028082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P07AtanSeries.lo = N3.frac (2151325152420937294574628635578651432317862745088261797291031919923323767216318090410502324825241428285310967831047582330475562963416219917568241003) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5105f4a79caede7c
  have hBridge9 : q11EdgeS005G028082P07AtanSeries.hi = N3.frac (2151325152457478161939204111905456904576794607832918949837236937573697720480329899714034431557475925361221358927654820231071779150572143728085635733) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1cb51cdf1580a502
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((463647609000806116214 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (2151325152420937294574628635578651432317862745088261797291031919923323767216318090410502324825241428285310967831047582330475562963416219917568241003 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (1981663756950601870747983554765540173061823540044458009104591966478878871870152324171754844818056696228595635875350389744847704399033550174553984171283418898686843 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G028082P07AtanSeries.lo) = N3.frac (1981663756950601870747983554765540173061823540044458009104591966478878871870152324171754844818056696228595635875350389744847704399033550174553984171283418898686843) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((463647609000806116215 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (2151325152457478161939204111905456904576794607832918949837236937573697720480329899714034431557475925361221358927654820231071779150572143728085635733 : Int) * 1000000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (396332751390817335884459083926919609400969692656491684273715128596726246861967803842184652759747144005829195127093286177451275895498246500501880554978738074931841 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G028082P07AtanSeries.hi) = N3.frac (396332751390817335884459083926919609400969692656491684273715128596726246861967803842184652759747144005829195127093286177451275895498246500501880554978738074931841) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G028082P07AtanShifted.lo = N3.frac (1981663756950601870747983554765540173061823540044458009104591966478878871870152324171754844818056696228595635875350389744847704399033550174553984171283418898686843) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_332b59b050aad3a9
  have hBridge21 : q11EdgeS005G028082P07AtanShifted.hi = N3.frac (396332751390817335884459083926919609400969692656491684273715128596726246861967803842184652759747144005829195127093286177451275895498246500501880554978738074931841) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_654124efbe550036
  have hInt22 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1981663756950601870747983554765540173061823540044458009104591966478878871870152324171754844818056696228595635875350389744847704399033550174553984171283418898686843 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (1981663756950601870747983554765540173061823540044458009104591966478878871870152324171754844818056696228595635875350389744847704399033550174553984171283418898686843 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G028082P07AtanSeries.lo) = q11EdgeS005G028082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt27 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt28 : (396332751390817335884459083926919609400969692656491684273715128596726246861967803842184652759747144005829195127093286177451275895498246500501880554978738074931841 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (396332751390817335884459083926919609400969692656491684273715128596726246861967803842184652759747144005829195127093286177451275895498246500501880554978738074931841 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G028082P07AtanSeries.hi) = q11EdgeS005G028082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G028082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bc16e9049bc27c96 : q11EdgeS005G028082P07AtanPositive.lo = N3.frac (807389877734696281233921197383598432948161778281077384161720050938638628422374967693586141659594243577177927549647961154537826607647911467808480764528396545174911) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_344e7de91bbb1bd4 : q11EdgeS005G028082P07AtanPositive.hi = N3.frac (4036949388676966214863075692440739814159279159733985463467988965309015269028126584619454614281314036933970122937217055672892652078190018081087223407674888437177477) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G028082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P07AtanPositive_exact : atanP q11EdgeS005G028082P07AtanMagnitude = q11EdgeS005G028082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082P07AtanMagnitude q11EdgeS005G028082P07AtanReduced q11EdgeS005G028082P07AtanShifted q11EdgeS005G028082P07AtanPositive
    q11EdgeS005G028082P07AtanReduced_exact q11EdgeS005G028082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P07AtanMagnitude = N3.frac (2169072387502400666317) (1233859071090625000000) := by simp only [q11EdgeS005G028082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1233859071090625000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1233859071090625000000 < (2169072387502400666317 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G028082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G028082P07AtanShifted.lo = N3.frac (1981663756950601870747983554765540173061823540044458009104591966478878871870152324171754844818056696228595635875350389744847704399033550174553984171283418898686843) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_332b59b050aad3a9
  have hBridge24 : q11EdgeS005G028082P07AtanShifted.hi = N3.frac (396332751390817335884459083926919609400969692656491684273715128596726246861967803842184652759747144005829195127093286177451275895498246500501880554978738074931841) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_654124efbe550036
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) - (396332751390817335884459083926919609400969692656491684273715128596726246861967803842184652759747144005829195127093286177451275895498246500501880554978738074931841 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (807389877734696281233921197383598432948161778281077384161720050938638628422374967693586141659594243577177927549647961154537826607647911467808480764528396545174911 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082P07AtanShifted.hi) = N3.frac (807389877734696281233921197383598432948161778281077384161720050938638628422374967693586141659594243577177927549647961154537826607647911467808480764528396545174911) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) - (1981663756950601870747983554765540173061823540044458009104591966478878871870152324171754844818056696228595635875350389744847704399033550174553984171283418898686843 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (4036949388676966214863075692440739814159279159733985463467988965309015269028126584619454614281314036933970122937217055672892652078190018081087223407674888437177477 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082P07AtanShifted.lo) = N3.frac (4036949388676966214863075692440739814159279159733985463467988965309015269028126584619454614281314036933970122937217055672892652078190018081087223407674888437177477) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G028082P07AtanPositive.lo = N3.frac (807389877734696281233921197383598432948161778281077384161720050938638628422374967693586141659594243577177927549647961154537826607647911467808480764528396545174911) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bc16e9049bc27c96
  have hBridge46 : q11EdgeS005G028082P07AtanPositive.hi = N3.frac (4036949388676966214863075692440739814159279159733985463467988965309015269028126584619454614281314036933970122937217055672892652078190018081087223407674888437177477) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_344e7de91bbb1bd4
  have hInt47 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (807389877734696281233921197383598432948161778281077384161720050938638628422374967693586141659594243577177927549647961154537826607647911467808480764528396545174911 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (807389877734696281233921197383598432948161778281077384161720050938638628422374967693586141659594243577177927549647961154537826607647911467808480764528396545174911 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082P07AtanShifted.hi) = q11EdgeS005G028082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (4036949388676966214863075692440739814159279159733985463467988965309015269028126584619454614281314036933970122937217055672892652078190018081087223407674888437177477 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (4036949388676966214863075692440739814159279159733985463467988965309015269028126584619454614281314036933970122937217055672892652078190018081087223407674888437177477 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082P07AtanShifted.lo) = q11EdgeS005G028082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G028082P07AtanValue_exact : atanI q11EdgeS005G028082P07AtanArgument = q11EdgeS005G028082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G028082P07AtanArgument q11EdgeS005G028082P07AtanMagnitude q11EdgeS005G028082P07AtanPositive q11EdgeS005G028082P07AtanValue
    q11EdgeS005G028082P07AtanMagnitude_exact q11EdgeS005G028082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P07AtanArgument = N3.frac (-2169072387502400666317) (1233859071090625000000) := by simp only [q11EdgeS005G028082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1233859071090625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2169072387502400666317 : Int) * 1 < (0 : Int) * 1233859071090625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G028082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P07AtanPositive.lo = N3.frac (807389877734696281233921197383598432948161778281077384161720050938638628422374967693586141659594243577177927549647961154537826607647911467808480764528396545174911) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bc16e9049bc27c96
  have hBridge10 : q11EdgeS005G028082P07AtanPositive.hi = N3.frac (4036949388676966214863075692440739814159279159733985463467988965309015269028126584619454614281314036933970122937217055672892652078190018081087223407674888437177477) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_344e7de91bbb1bd4
  have hBridge11 : (-q11EdgeS005G028082P07AtanPositive.hi) = N3.frac (-4036949388676966214863075692440739814159279159733985463467988965309015269028126584619454614281314036933970122937217055672892652078190018081087223407674888437177477) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (4036949388676966214863075692440739814159279159733985463467988965309015269028126584619454614281314036933970122937217055672892652078190018081087223407674888437177477) (((613689422607421875 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : (-1158448092828 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) ≤ (-4036949388676966214863075692440739814159279159733985463467988965309015269028126584619454614281314036933970122937217055672892652078190018081087223407674888437177477 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 389818197179673277327234583923098257902724060775103001189399702649133454401481434548073546134319115781926005002387358600081621930388660235949763039791548725198848 rfl
  have hInt14 : (-4036949388676966214863075692440739814159279159733985463467988965309015269028126584619454614281314036933970122937217055672892652078190018081087223407674888437177477 : Int) * 1099511627776 < ((-1158448092828 : Int)+1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3441749933558281817761834434196527821178282761438849894123610519821963946131277614957955539637922635777042787296168324217798574354138186830162236960208451274801151 rfl
  have hBridge15 : (rdn (-q11EdgeS005G028082P07AtanPositive.hi)) = N3.frac (-1158448092828) 1099511627776 := root129_rdn_cert (-1158448092828 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G028082P07AtanPositive.lo) = N3.frac (-807389877734696281233921197383598432948161778281077384161720050938638628422374967693586141659594243577177927549647961154537826607647911467808480764528396545174911) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (807389877734696281233921197383598432948161778281077384161720050938638628422374967693586141659594243577177927549647961154537826607647911467808480764528396545174911) (((122737884521484375 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt18 : ((-1158448092826 : Int)-1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) < (-807389877734696281233921197383598432948161778281077384161720050938638628422374967693586141659594243577177927549647961154537826607647911467808480764528396545174911 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 77967549097309984579562114796699341731719946161401448839357525268891338706623159152978674751534088523038444621707289816308258106549247571522553639518887754072063 rfl
  have hInt19 : (-807389877734696281233921197383598432948161778281077384161720050938638628422374967693586141659594243577177927549647961154537826607647911467808480764528396545174911 : Int) * 1099511627776 ≤ (-1158448092826 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 688346077050281034438251688827225874084481418281389130223244519225328141399928650748227142402914261788755313838003846747267781150356121841699846360481112245927936 rfl
  have hBridge20 : (rup (-q11EdgeS005G028082P07AtanPositive.lo)) = N3.frac (-1158448092826) 1099511627776 := root129_rup_cert (-1158448092826 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G028082P07AtanValue.lo = N3.frac (-289612023207) (274877906944) := by simp only [q11EdgeS005G028082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G028082P07AtanValue.hi = N3.frac (-579224046413) (549755813888) := by simp only [q11EdgeS005G028082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1158448092828 : Int) * 274877906944 = (-289612023207 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G028082P07AtanPositive.hi)) = q11EdgeS005G028082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1158448092826 : Int) * 549755813888 = (-579224046413 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G028082P07AtanPositive.lo)) = q11EdgeS005G028082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G028082P07 : EV := ⟨⟨((55185607867 : Rat) / 274877906944), ((220742431481 : Rat) / 1099511627776)⟩, ⟨((58888474325 : Rat) / 274877906944), ((471107794619 : Rat) / 2199023255552)⟩, ⟨((-289612023207 : Rat) / 274877906944), ((-579224046413 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G028082P07AtU_exact : edge q11EdgeS005G028082P07U q11EdgeS005G028082Y = q11EdgeS005G028082P07 := by
  refine q11Edge082_exact q11EdgeS005G028082P07U q11EdgeS005G028082Y q11EdgeS005G028082P07LogArgument q11EdgeS005G028082P07AtanArgument q11EdgeS005G028082P07LogValue q11EdgeS005G028082P07AtanValue q11EdgeS005G028082P07
    q11EdgeS005G028082P07LogArgument_exact q11EdgeS005G028082P07AtanArgument_exact q11EdgeS005G028082P07LogValue_exact q11EdgeS005G028082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P07U = N3.frac (-2169072387502400666317) (2014226111592221350625) := by simp only [q11EdgeS005G028082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (2014226111592221350625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-2169072387502400666317 : Int) * 1 < (0 : Int) * 2014226111592221350625 := by decide +kernel
  have hBridge19 : q11EdgeS005G028082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3222761778547554161 ≤ (1974174513745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G028082P07LogValue.lo = N3.frac (58888474325) (137438953472) := by simp only [q11EdgeS005G028082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G028082P07LogValue.hi = N3.frac (471107794619) (1099511627776) := by simp only [q11EdgeS005G028082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (58888474325 : Int) * (274877906944 : Int) = (58888474325 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P07LogValue.lo) = N3.frac (58888474325) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (471107794619 : Int) * (2199023255552 : Int) = (471107794619 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P07LogValue.hi) = N3.frac (471107794619) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G028082P07AtanValue.lo = N3.frac (-289612023207) (274877906944) := by simp only [q11EdgeS005G028082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G028082P07AtanValue.hi = N3.frac (-579224046413) (549755813888) := by simp only [q11EdgeS005G028082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((471107794619 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1727915460933 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1727915460933) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2014226111592221350625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4429330061331372640730789969920000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-2169072387502400666317 : Int) * (-1727915460933 : Int) * (4429330061331372640730789969920000 : Int) = (3747973714248253435983185382493761 : Int) * 2014226111592221350625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P07LogValue.hi) - (1 : Rat))) = N3.frac (3747973714248253435983185382493761) (4429330061331372640730789969920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (13841656441660539502283718656 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1974174513745000000 : Int) * (-289612023207 : Int) * (13841656441660539502283718656 : Int) = (-8933510548271638757503359375 : Int) * 3222761778547554161 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G028082Y * q11EdgeS005G028082P07AtanValue.lo) = N3.frac (-8933510548271638757503359375) (13841656441660539502283718656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4429330061331372640730789969920000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (13841656441660539502283718656 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4429330061331372640730789969920000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3747973714248253435983185382493761 : Int) * 13841656441660539502283718656 + (-8933510548271638757503359375 : Int) * 4429330061331372640730789969920000) * (4429330061331372640730789969920000 : Int) = (889250338801329033582110382493761 : Int) * 4429330061331372640730789969920000 * 13841656441660539502283718656 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P07AtanValue.lo)) = N3.frac (889250338801329033582110382493761) (4429330061331372640730789969920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((58888474325 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-215989432619 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P07LogValue.lo) - (1 : Rat)) = N3.frac (-215989432619) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2014226111592221350625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (553666257666421580091348746240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-2169072387502400666317 : Int) * (-215989432619 : Int) * (553666257666421580091348746240000 : Int) = (468496714286183226418216374394223 : Int) * 2014226111592221350625 * 274877906944 := by decide +kernel
  have hBridge67 : (q11EdgeS005G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P07LogValue.lo) - (1 : Rat))) = N3.frac (468496714286183226418216374394223) (553666257666421580091348746240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1974174513745000000 : Int) * (-579224046413 : Int) * (27683312883321079004567437312 : Int) = (-17867021096512431038229453125 : Int) * 3222761778547554161 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G028082Y * q11EdgeS005G028082P07AtanValue.hi) = N3.frac (-17867021096512431038229453125) (27683312883321079004567437312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (553666257666421580091348746240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (553666257666421580091348746240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((468496714286183226418216374394223 : Int) * 27683312883321079004567437312 + (-17867021096512431038229453125 : Int) * 553666257666421580091348746240000) * (553666257666421580091348746240000 : Int) = (111156292355934605653627311894223 : Int) * 553666257666421580091348746240000 * 27683312883321079004567437312 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P07AtanValue.hi)) = N3.frac (111156292355934605653627311894223) (553666257666421580091348746240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4429330061331372640730789969920000 : Nat) := by decide +kernel
  have hInt79 : (220742431468 : Int) * 4429330061331372640730789969920000 ≤ (889250338801329033582110382493761 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (889250338801329033582110382493761 : Int) * 1099511627776 < ((220742431468 : Int)+1) * 4429330061331372640730789969920000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P07AtanValue.lo))) = N3.frac (220742431468) 1099511627776 := root129_rdn_cert (220742431468 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (553666257666421580091348746240000 : Nat) := by decide +kernel
  have hInt83 : ((220742431481 : Int)-1) * 553666257666421580091348746240000 < (111156292355934605653627311894223 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (111156292355934605653627311894223 : Int) * 1099511627776 ≤ (220742431481 : Int) * 553666257666421580091348746240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P07AtanValue.hi))) = N3.frac (220742431481) 1099511627776 := root129_rup_cert (220742431481 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G028082P07.g.lo = N3.frac (55185607867) (274877906944) := by simp only [q11EdgeS005G028082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (220742431468 : Int) * 274877906944 = (55185607867 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P07AtanValue.lo))) = q11EdgeS005G028082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G028082P07.g.hi = N3.frac (220742431481) (1099511627776) := by simp only [q11EdgeS005G028082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (220742431481 : Int) * 1099511627776 = (220742431481 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G028082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P07AtanValue.hi))) = q11EdgeS005G028082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G028082P07.l.lo = N3.frac (58888474325) (274877906944) := by simp only [q11EdgeS005G028082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (58888474325 : Int) * 274877906944 = (58888474325 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P07LogValue.lo) = q11EdgeS005G028082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G028082P07.l.hi = N3.frac (471107794619) (2199023255552) := by simp only [q11EdgeS005G028082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (471107794619 : Int) * 2199023255552 = (471107794619 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P07LogValue.hi) = q11EdgeS005G028082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G028082P07.a.lo = N3.frac (-289612023207) (274877906944) := by simp only [q11EdgeS005G028082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-289612023207 : Int) * 274877906944 = (-289612023207 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G028082P07AtanValue.lo = q11EdgeS005G028082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G028082P07.a.hi = N3.frac (-579224046413) (549755813888) := by simp only [q11EdgeS005G028082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-579224046413 : Int) * 549755813888 = (-579224046413 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G028082P07AtanValue.hi = q11EdgeS005G028082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G028082P07_exact : edge (q11EdgeS005G028082X - pinnedEdge 7) q11EdgeS005G028082Y = q11EdgeS005G028082P07 := by
  rw [q11EdgeS005G028082P07U_exact]
  exact q11EdgeS005G028082P07AtU_exact

end Li2Lean.P0.Q11Data
end
