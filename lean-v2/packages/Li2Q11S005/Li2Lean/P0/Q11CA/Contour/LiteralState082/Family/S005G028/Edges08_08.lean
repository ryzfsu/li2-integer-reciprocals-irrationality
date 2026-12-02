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

def q11EdgeS005G028082P08U : Rat := ((-19366805211611426681161 : Rat) / 16113808892737770805000)
def q11EdgeS005G028082P08LogArgument : Rat := ((472507269372507197239206048246377555152307921 : Rat) / 259654837031674863180278301880710348025000000)
def q11EdgeS005G028082P08AtanArgument : Rat := ((-2766686458801632383023 : Rat) / 1410124652675000000000)
theorem q11EdgeS005G028082P08U_exact : q11EdgeS005G028082X - pinnedEdge 8 = q11EdgeS005G028082P08U := by
  have hBridge1 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((775455904310786825089 : Int) * 32 - (40 : Int) * 16113808892737770805000) * (16113808892737770805000 : Int) = (-19366805211611426681161 : Int) * 16113808892737770805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082X - pinnedEdge 8) = N3.frac (-19366805211611426681161) (16113808892737770805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G028082P08U = N3.frac (-19366805211611426681161) (16113808892737770805000) := by simp only [q11EdgeS005G028082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-19366805211611426681161 : Int) * 16113808892737770805000 = (-19366805211611426681161 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G028082X - pinnedEdge 8) = q11EdgeS005G028082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G028082P08LogArgument_exact : q11EdgeS005G028082P08U ^ 2 + q11EdgeS005G028082Y ^ 2 = q11EdgeS005G028082P08LogArgument := by
  have hBridge1 : q11EdgeS005G028082P08U = N3.frac (-19366805211611426681161) (16113808892737770805000) := by simp only [q11EdgeS005G028082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-19366805211611426681161 : Int) * (-19366805211611426681161 : Int) * (259654837031674863180278301880710348025000000 : Int) = (375073144104499517391080423246377555152307921 : Int) * 16113808892737770805000 * 16113808892737770805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P08U * q11EdgeS005G028082P08U) = N3.frac (375073144104499517391080423246377555152307921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P08U ^ 2) = (q11EdgeS005G028082P08U * q11EdgeS005G028082P08U) := pow_two q11EdgeS005G028082P08U
  have hBridge8 : (q11EdgeS005G028082P08U ^ 2) = N3.frac (375073144104499517391080423246377555152307921) (259654837031674863180278301880710348025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1974174513745000000 : Int) * (1974174513745000000 : Int) * (10386193481266994527211132075228413921 : Int) = (3897365010720307193925025000000000000 : Int) * 3222761778547554161 * 3222761778547554161 := by decide +kernel
  have hBridge14 : (q11EdgeS005G028082Y * q11EdgeS005G028082Y) = N3.frac (3897365010720307193925025000000000000) (10386193481266994527211132075228413921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G028082Y ^ 2) = (q11EdgeS005G028082Y * q11EdgeS005G028082Y) := pow_two q11EdgeS005G028082Y
  have hBridge16 : (q11EdgeS005G028082Y ^ 2) = N3.frac (3897365010720307193925025000000000000) (10386193481266994527211132075228413921) := hBridge15.trans hBridge14
  have hInt17 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10386193481266994527211132075228413921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((375073144104499517391080423246377555152307921 : Int) * 10386193481266994527211132075228413921 + (3897365010720307193925025000000000000 : Int) * 259654837031674863180278301880710348025000000) * (259654837031674863180278301880710348025000000 : Int) = (472507269372507197239206048246377555152307921 : Int) * 259654837031674863180278301880710348025000000 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G028082P08U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = N3.frac (472507269372507197239206048246377555152307921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082P08LogArgument = N3.frac (472507269372507197239206048246377555152307921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (472507269372507197239206048246377555152307921 : Int) * 259654837031674863180278301880710348025000000 = (472507269372507197239206048246377555152307921 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G028082P08U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = q11EdgeS005G028082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G028082P08AtanArgument_exact : q11EdgeS005G028082P08U / q11EdgeS005G028082Y = q11EdgeS005G028082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G028082P08U = N3.frac (-19366805211611426681161) (16113808892737770805000) := by simp only [q11EdgeS005G028082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1974174513745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-19366805211611426681161 : Int) * 3222761778547554161 * (1410124652675000000000 : Int) = (-2766686458801632383023 : Int) * 16113808892737770805000 * (1974174513745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P08U / q11EdgeS005G028082Y) = N3.frac (-2766686458801632383023) (1410124652675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G028082P08AtanArgument = N3.frac (-2766686458801632383023) (1410124652675000000000) := by simp only [q11EdgeS005G028082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2766686458801632383023 : Int) * 1410124652675000000000 = (-2766686458801632383023 : Int) * 1410124652675000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P08U / q11EdgeS005G028082Y) = q11EdgeS005G028082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G028082P08LogK : Int := 1
def q11EdgeS005G028082P08LogDown : Rat := ((1000418946211 : Rat) / 1099511627776)
def q11EdgeS005G028082P08LogUp : Rat := ((250104736553 : Rat) / 274877906944)
def q11EdgeS005G028082P08LogY : Rat := ((-99092681565 : Rat) / 2099930573987)
theorem q11EdgeS005G028082P08LogK_exact : logRed q11EdgeS005G028082P08LogArgument = q11EdgeS005G028082P08LogK := by
  have hBridge1 : q11EdgeS005G028082P08LogArgument = N3.frac (472507269372507197239206048246377555152307921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (259654837031674863180278301880710348025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-80385289470558748077972042999574195937909519 : Int) * 472507269372507197239206048246377555152307921 + (146281248058624959565934730644728906718022917 : Int) * 259654837031674863180278301880710348025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G028082P08LogArgument.num = (472507269372507197239206048246377555152307921 : Int) ∧ q11EdgeS005G028082P08LogArgument.den = (259654837031674863180278301880710348025000000 : Nat) := N3.canonical hInt2 (-80385289470558748077972042999574195937909519) (146281248058624959565934730644728906718022917) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 472507269372507197239206048246377555152307921 := by decide +kernel
  have hInt6 : (472507269372507197239206048246377555152307921 : Nat) < 2 ^ (148 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 472507269372507197239206048246377555152307921 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 259654837031674863180278301880710348025000000 := by decide +kernel
  have hInt9 : (259654837031674863180278301880710348025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 259654837031674863180278301880710348025000000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (519309674063349726360556603761420696050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (472507269372507197239206048246377555152307921 : Int) * 1 * (519309674063349726360556603761420696050000000 : Int) = (472507269372507197239206048246377555152307921 : Int) * 259654837031674863180278301880710348025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P08LogArgument / pow2z (1 : Int)) = N3.frac (472507269372507197239206048246377555152307921) (519309674063349726360556603761420696050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (519309674063349726360556603761420696050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (472507269372507197239206048246377555152307921 : Int) * 3 ≤ (4 : Int) * 519309674063349726360556603761420696050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G028082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (519309674063349726360556603761420696050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 519309674063349726360556603761420696050000000 ≤ (472507269372507197239206048246377555152307921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G028082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 147 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G028082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G028082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 472507269372507197239206048246377555152307921 : Int) - (Nat.log2 259654837031674863180278301880710348025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G028082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G028082P08LogDown_exact : rdn (q11EdgeS005G028082P08LogArgument / pow2z q11EdgeS005G028082P08LogK) = q11EdgeS005G028082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G028082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G028082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P08LogArgument = N3.frac (472507269372507197239206048246377555152307921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (519309674063349726360556603761420696050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (472507269372507197239206048246377555152307921 : Int) * 1 * (519309674063349726360556603761420696050000000 : Int) = (472507269372507197239206048246377555152307921 : Int) * 259654837031674863180278301880710348025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P08LogArgument / pow2z q11EdgeS005G028082P08LogK) = N3.frac (472507269372507197239206048246377555152307921) (519309674063349726360556603761420696050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (519309674063349726360556603761420696050000000 : Nat) := by decide +kernel
  have hInt17 : (1000418946211 : Int) * 519309674063349726360556603761420696050000000 ≤ (472507269372507197239206048246377555152307921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (472507269372507197239206048246377555152307921 : Int) * 1099511627776 < ((1000418946211 : Int)+1) * 519309674063349726360556603761420696050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G028082P08LogArgument / pow2z q11EdgeS005G028082P08LogK)) = N3.frac (1000418946211) 1099511627776 := root129_rdn_cert (1000418946211 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082P08LogDown = N3.frac (1000418946211) (1099511627776) := by simp only [q11EdgeS005G028082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1000418946211 : Int) * 1099511627776 = (1000418946211 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G028082P08LogArgument / pow2z q11EdgeS005G028082P08LogK)) = q11EdgeS005G028082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082P08LogUp_exact : rup (q11EdgeS005G028082P08LogArgument / pow2z q11EdgeS005G028082P08LogK) = q11EdgeS005G028082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G028082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G028082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P08LogArgument = N3.frac (472507269372507197239206048246377555152307921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (519309674063349726360556603761420696050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (472507269372507197239206048246377555152307921 : Int) * 1 * (519309674063349726360556603761420696050000000 : Int) = (472507269372507197239206048246377555152307921 : Int) * 259654837031674863180278301880710348025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P08LogArgument / pow2z q11EdgeS005G028082P08LogK) = N3.frac (472507269372507197239206048246377555152307921) (519309674063349726360556603761420696050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (519309674063349726360556603761420696050000000 : Nat) := by decide +kernel
  have hInt17 : ((1000418946212 : Int)-1) * 519309674063349726360556603761420696050000000 < (472507269372507197239206048246377555152307921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (472507269372507197239206048246377555152307921 : Int) * 1099511627776 ≤ (1000418946212 : Int) * 519309674063349726360556603761420696050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G028082P08LogArgument / pow2z q11EdgeS005G028082P08LogK)) = N3.frac (1000418946212) 1099511627776 := root129_rup_cert (1000418946212 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082P08LogUp = N3.frac (250104736553) (274877906944) := by simp only [q11EdgeS005G028082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1000418946212 : Int) * 274877906944 = (250104736553 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G028082P08LogArgument / pow2z q11EdgeS005G028082P08LogK)) = q11EdgeS005G028082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082P08LogY_exact : logCoordinate q11EdgeS005G028082P08LogDown = q11EdgeS005G028082P08LogY := by
  have hBridge1 : q11EdgeS005G028082P08LogDown = N3.frac (1000418946211) (1099511627776) := by simp only [q11EdgeS005G028082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1000418946211 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-99092681565 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082P08LogDown - (1 : Rat)) = N3.frac (-99092681565) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1000418946211 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2099930573987 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P08LogDown + (1 : Rat)) = N3.frac (2099930573987) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-99092681565 : Int) * 1099511627776 * (2099930573987 : Int) = (-99092681565 : Int) * 1099511627776 * (2099930573987 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G028082P08LogDown - (1 : Rat)) / (q11EdgeS005G028082P08LogDown + (1 : Rat))) = N3.frac (-99092681565) (2099930573987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G028082P08LogDown = ((q11EdgeS005G028082P08LogDown - (1 : Rat)) / (q11EdgeS005G028082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G028082P08LogDown = N3.frac (-99092681565) (2099930573987) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G028082P08LogY = N3.frac (-99092681565) (2099930573987) := by simp only [q11EdgeS005G028082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-99092681565 : Int) * 2099930573987 = (-99092681565 : Int) * 2099930573987 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G028082P08LogDown = q11EdgeS005G028082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G028082P08LogH0 : Rat := ((128488056560738727706094081071844028876522116298479448247915837567823854999534955121477061348087946942122515280288988614513148 : Rat) / 128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373)
def q11EdgeS005G028082P08LogH1 : Rat := ((29154862429640388106722489098751870879128974730648876935848233330989953559489346327182017181258864397 : Rat) / 87347699962675181282131985923326525839411797586849594290855117712639380794309236406665388699961012551)
def q11EdgeS005G028082P08LogH2 : Rat := ((6613201523700754173082316706624717089002343956596505688939147093248993955168 : Rat) / 33013407286505844045312499101081825860779113334637888355721083195475617901465)
def q11EdgeS005G028082P08LogH3 : Rat := ((214271946291544976963723587134383386496210293104871 : Rat) / 1497305679893720405696793195851228343823230038175197)
def q11EdgeS005G028082P08LogH4 : Rat := ((48595166807076766509480884 : Rat) / 436561133140971756826540731)
def q11EdgeS005G028082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P08LogP1 : Rat := ((9819359539742490849225 : Rat) / 4409708415565371281076169)
def q11EdgeS005G028082P08LogP2 : Rat := ((96419821770731861727466721675732861683100625 : Rat) / 19445528310308057216841470075989978491210779716561)
def q11EdgeS005G028082P08LogP3 : Rat := ((946780896724706612813503215055457581868663324735936720887378265625 : Rat) / 85749109835080114403409088574238508729296398271786723001872943364871734809)
def q11EdgeS005G028082P08LogP4 : Rat := ((9296782030299697887545786856748847089225727168357903690744655922033650830902713875390625 : Rat) / 378128571266992126762476129538210068568882240635712529397641202219218098676663361067815535497666721)
def q11EdgeS005G028082P08LogP5 : Rat := ((91288445318129901065627813836862428027179323092645520084709057601375730913601030267768673843617850984853515625 : Rat) / 1667436742881765427871958501530726038798237832900039202244899529057078876983531099421974745162571321184348463086161377471849)
def q11EdgeS005G028082P08LogP6 : Rat := ((896394066402839568958586984353794500432896427268727585373822998357356664985060369374386765818059231126801776194142686303633056640625 : Rat) / 7352909837508633204779589287496876467213052107429176019747802430330117747608116064562252704225370099598373079439508118974298870348128636529222266481)
theorem q11EdgeS005G028082P08LogH6_exact : hsum (q11EdgeS005G028082P08LogY ^ 2) 6 0 = q11EdgeS005G028082P08LogH6 := by
  have hBridge1 : q11EdgeS005G028082P08LogY = N3.frac (-99092681565) (2099930573987) := by simp only [q11EdgeS005G028082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-99092681565 : Int) * (-99092681565 : Int) * (4409708415565371281076169 : Int) = (9819359539742490849225 : Int) * 2099930573987 * 2099930573987 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) = N3.frac (9819359539742490849225) (4409708415565371281076169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P08LogY ^ 2) = (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) := pow_two q11EdgeS005G028082P08LogY
  have hBridge8 : (q11EdgeS005G028082P08LogY ^ 2) = N3.frac (9819359539742490849225) (4409708415565371281076169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G028082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G028082P08LogH5_exact : hsum (q11EdgeS005G028082P08LogY ^ 2) 5 1 = q11EdgeS005G028082P08LogH5 := by
  have hBridge1 : q11EdgeS005G028082P08LogY = N3.frac (-99092681565) (2099930573987) := by simp only [q11EdgeS005G028082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-99092681565 : Int) * (-99092681565 : Int) * (4409708415565371281076169 : Int) = (9819359539742490849225 : Int) * 2099930573987 * 2099930573987 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) = N3.frac (9819359539742490849225) (4409708415565371281076169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P08LogY ^ 2) = (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) := pow_two q11EdgeS005G028082P08LogY
  have hBridge8 : (q11EdgeS005G028082P08LogY ^ 2) = N3.frac (9819359539742490849225) (4409708415565371281076169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9819359539742490849225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4409708415565371281076169 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH6)) = q11EdgeS005G028082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P08LogY ^ 2) 5 0 q11EdgeS005G028082P08LogH6 q11EdgeS005G028082P08LogH5 q11EdgeS005G028082P08LogH6_exact hBridge32
theorem q11EdgeS005G028082P08LogH4_exact : hsum (q11EdgeS005G028082P08LogY ^ 2) 4 2 = q11EdgeS005G028082P08LogH4 := by
  have hBridge1 : q11EdgeS005G028082P08LogY = N3.frac (-99092681565) (2099930573987) := by simp only [q11EdgeS005G028082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-99092681565 : Int) * (-99092681565 : Int) * (4409708415565371281076169 : Int) = (9819359539742490849225 : Int) * 2099930573987 * 2099930573987 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) = N3.frac (9819359539742490849225) (4409708415565371281076169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P08LogY ^ 2) = (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) := pow_two q11EdgeS005G028082P08LogY
  have hBridge8 : (q11EdgeS005G028082P08LogY ^ 2) = N3.frac (9819359539742490849225) (4409708415565371281076169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P08LogH4 = N3.frac (48595166807076766509480884) (436561133140971756826540731) := by simp only [q11EdgeS005G028082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48506792571219084091837859 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9819359539742490849225 : Int) * (1 : Int) * (48506792571219084091837859 : Int) = (9819359539742490849225 : Int) * 4409708415565371281076169 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH5) = N3.frac (9819359539742490849225) (48506792571219084091837859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48506792571219084091837859 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (436561133140971756826540731 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48506792571219084091837859 + (9819359539742490849225 : Int) * 9) * (436561133140971756826540731 : Int) = (48595166807076766509480884 : Int) * 9 * 48506792571219084091837859 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH5)) = N3.frac (48595166807076766509480884) (436561133140971756826540731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (436561133140971756826540731 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (436561133140971756826540731 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48595166807076766509480884 : Int) * 436561133140971756826540731 = (48595166807076766509480884 : Int) * 436561133140971756826540731 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH5)) = q11EdgeS005G028082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P08LogY ^ 2) 4 1 q11EdgeS005G028082P08LogH5 q11EdgeS005G028082P08LogH4 q11EdgeS005G028082P08LogH5_exact hBridge32
theorem q11EdgeS005G028082P08LogH3_exact : hsum (q11EdgeS005G028082P08LogY ^ 2) 3 3 = q11EdgeS005G028082P08LogH3 := by
  have hBridge1 : q11EdgeS005G028082P08LogY = N3.frac (-99092681565) (2099930573987) := by simp only [q11EdgeS005G028082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-99092681565 : Int) * (-99092681565 : Int) * (4409708415565371281076169 : Int) = (9819359539742490849225 : Int) * 2099930573987 * 2099930573987 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) = N3.frac (9819359539742490849225) (4409708415565371281076169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P08LogY ^ 2) = (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) := pow_two q11EdgeS005G028082P08LogY
  have hBridge8 : (q11EdgeS005G028082P08LogY ^ 2) = N3.frac (9819359539742490849225) (4409708415565371281076169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P08LogH3 = N3.frac (214271946291544976963723587134383386496210293104871) (1497305679893720405696793195851228343823230038175197) := by simp only [q11EdgeS005G028082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P08LogH4 = N3.frac (48595166807076766509480884) (436561133140971756826540731) := by simp only [q11EdgeS005G028082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (436561133140971756826540731 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (213900811413388629385256170835889763403318576882171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9819359539742490849225 : Int) * (48595166807076766509480884 : Int) * (213900811413388629385256170835889763403318576882171 : Int) = (53019268308049654066773756927660441841673746100 : Int) * 4409708415565371281076169 * 436561133140971756826540731 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH4) = N3.frac (53019268308049654066773756927660441841673746100) (213900811413388629385256170835889763403318576882171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (213900811413388629385256170835889763403318576882171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1497305679893720405696793195851228343823230038175197 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 213900811413388629385256170835889763403318576882171 + (53019268308049654066773756927660441841673746100 : Int) * 7) * (1497305679893720405696793195851228343823230038175197 : Int) = (214271946291544976963723587134383386496210293104871 : Int) * 7 * 213900811413388629385256170835889763403318576882171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH4)) = N3.frac (214271946291544976963723587134383386496210293104871) (1497305679893720405696793195851228343823230038175197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1497305679893720405696793195851228343823230038175197 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1497305679893720405696793195851228343823230038175197 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (214271946291544976963723587134383386496210293104871 : Int) * 1497305679893720405696793195851228343823230038175197 = (214271946291544976963723587134383386496210293104871 : Int) * 1497305679893720405696793195851228343823230038175197 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH4)) = q11EdgeS005G028082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P08LogY ^ 2) 3 2 q11EdgeS005G028082P08LogH4 q11EdgeS005G028082P08LogH3 q11EdgeS005G028082P08LogH4_exact hBridge32
theorem q11EdgeS005G028082P08LogH2_exact : hsum (q11EdgeS005G028082P08LogY ^ 2) 2 4 = q11EdgeS005G028082P08LogH2 := by
  have hBridge1 : q11EdgeS005G028082P08LogY = N3.frac (-99092681565) (2099930573987) := by simp only [q11EdgeS005G028082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-99092681565 : Int) * (-99092681565 : Int) * (4409708415565371281076169 : Int) = (9819359539742490849225 : Int) * 2099930573987 * 2099930573987 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) = N3.frac (9819359539742490849225) (4409708415565371281076169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P08LogY ^ 2) = (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) := pow_two q11EdgeS005G028082P08LogY
  have hBridge8 : (q11EdgeS005G028082P08LogY ^ 2) = N3.frac (9819359539742490849225) (4409708415565371281076169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P08LogH2 = N3.frac (6613201523700754173082316706624717089002343956596505688939147093248993955168) (33013407286505844045312499101081825860779113334637888355721083195475617901465) := by simp only [q11EdgeS005G028082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P08LogH3 = N3.frac (214271946291544976963723587134383386496210293104871) (1497305679893720405696793195851228343823230038175197) := by simp only [q11EdgeS005G028082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1497305679893720405696793195851228343823230038175197 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6602681457301168809062499820216365172155822666927577671144216639095123580293 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9819359539742490849225 : Int) * (214271946291544976963723587134383386496210293104871 : Int) * (6602681457301168809062499820216365172155822666927577671144216639095123580293 : Int) = (2104013279917072803963377281670383369304257933785603558986090830774074975 : Int) * 4409708415565371281076169 * 1497305679893720405696793195851228343823230038175197 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH3) = N3.frac (2104013279917072803963377281670383369304257933785603558986090830774074975) (6602681457301168809062499820216365172155822666927577671144216639095123580293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6602681457301168809062499820216365172155822666927577671144216639095123580293 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33013407286505844045312499101081825860779113334637888355721083195475617901465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6602681457301168809062499820216365172155822666927577671144216639095123580293 + (2104013279917072803963377281670383369304257933785603558986090830774074975 : Int) * 5) * (33013407286505844045312499101081825860779113334637888355721083195475617901465 : Int) = (6613201523700754173082316706624717089002343956596505688939147093248993955168 : Int) * 5 * 6602681457301168809062499820216365172155822666927577671144216639095123580293 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH3)) = N3.frac (6613201523700754173082316706624717089002343956596505688939147093248993955168) (33013407286505844045312499101081825860779113334637888355721083195475617901465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33013407286505844045312499101081825860779113334637888355721083195475617901465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33013407286505844045312499101081825860779113334637888355721083195475617901465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6613201523700754173082316706624717089002343956596505688939147093248993955168 : Int) * 33013407286505844045312499101081825860779113334637888355721083195475617901465 = (6613201523700754173082316706624717089002343956596505688939147093248993955168 : Int) * 33013407286505844045312499101081825860779113334637888355721083195475617901465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH3)) = q11EdgeS005G028082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P08LogY ^ 2) 2 3 q11EdgeS005G028082P08LogH3 q11EdgeS005G028082P08LogH2 q11EdgeS005G028082P08LogH3_exact hBridge32
theorem q11EdgeS005G028082P08LogH1_exact : hsum (q11EdgeS005G028082P08LogY ^ 2) 1 5 = q11EdgeS005G028082P08LogH1 := by
  have hBridge1 : q11EdgeS005G028082P08LogY = N3.frac (-99092681565) (2099930573987) := by simp only [q11EdgeS005G028082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-99092681565 : Int) * (-99092681565 : Int) * (4409708415565371281076169 : Int) = (9819359539742490849225 : Int) * 2099930573987 * 2099930573987 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) = N3.frac (9819359539742490849225) (4409708415565371281076169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P08LogY ^ 2) = (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) := pow_two q11EdgeS005G028082P08LogY
  have hBridge8 : (q11EdgeS005G028082P08LogY ^ 2) = N3.frac (9819359539742490849225) (4409708415565371281076169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P08LogH1 = N3.frac (29154862429640388106722489098751870879128974730648876935848233330989953559489346327182017181258864397) (87347699962675181282131985923326525839411797586849594290855117712639380794309236406665388699961012551) := by simp only [q11EdgeS005G028082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P08LogH2 = N3.frac (6613201523700754173082316706624717089002343956596505688939147093248993955168) (33013407286505844045312499101081825860779113334637888355721083195475617901465) := by simp only [q11EdgeS005G028082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33013407286505844045312499101081825860779113334637888355721083195475617901465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29115899987558393760710661974442175279803932528949864763618372570879793598103078802221796233320337517 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9819359539742490849225 : Int) * (6613201523700754173082316706624717089002343956596505688939147093248993955168 : Int) * (29115899987558393760710661974442175279803932528949864763618372570879793598103078802221796233320337517 : Int) = (12987480693998115337275708103231866441680733899670724076620253370053320462089174986740315979508960 : Int) * 4409708415565371281076169 * 33013407286505844045312499101081825860779113334637888355721083195475617901465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH2) = N3.frac (12987480693998115337275708103231866441680733899670724076620253370053320462089174986740315979508960) (29115899987558393760710661974442175279803932528949864763618372570879793598103078802221796233320337517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29115899987558393760710661974442175279803932528949864763618372570879793598103078802221796233320337517 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (87347699962675181282131985923326525839411797586849594290855117712639380794309236406665388699961012551 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 29115899987558393760710661974442175279803932528949864763618372570879793598103078802221796233320337517 + (12987480693998115337275708103231866441680733899670724076620253370053320462089174986740315979508960 : Int) * 3) * (87347699962675181282131985923326525839411797586849594290855117712639380794309236406665388699961012551 : Int) = (29154862429640388106722489098751870879128974730648876935848233330989953559489346327182017181258864397 : Int) * 3 * 29115899987558393760710661974442175279803932528949864763618372570879793598103078802221796233320337517 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH2)) = N3.frac (29154862429640388106722489098751870879128974730648876935848233330989953559489346327182017181258864397) (87347699962675181282131985923326525839411797586849594290855117712639380794309236406665388699961012551) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87347699962675181282131985923326525839411797586849594290855117712639380794309236406665388699961012551 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (87347699962675181282131985923326525839411797586849594290855117712639380794309236406665388699961012551 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29154862429640388106722489098751870879128974730648876935848233330989953559489346327182017181258864397 : Int) * 87347699962675181282131985923326525839411797586849594290855117712639380794309236406665388699961012551 = (29154862429640388106722489098751870879128974730648876935848233330989953559489346327182017181258864397 : Int) * 87347699962675181282131985923326525839411797586849594290855117712639380794309236406665388699961012551 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH2)) = q11EdgeS005G028082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P08LogY ^ 2) 1 4 q11EdgeS005G028082P08LogH2 q11EdgeS005G028082P08LogH1 q11EdgeS005G028082P08LogH2_exact hBridge32
theorem q11EdgeS005G028082P08LogH0_exact : hsum (q11EdgeS005G028082P08LogY ^ 2) 0 6 = q11EdgeS005G028082P08LogH0 := by
  have hBridge1 : q11EdgeS005G028082P08LogY = N3.frac (-99092681565) (2099930573987) := by simp only [q11EdgeS005G028082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-99092681565 : Int) * (-99092681565 : Int) * (4409708415565371281076169 : Int) = (9819359539742490849225 : Int) * 2099930573987 * 2099930573987 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) = N3.frac (9819359539742490849225) (4409708415565371281076169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P08LogY ^ 2) = (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) := pow_two q11EdgeS005G028082P08LogY
  have hBridge8 : (q11EdgeS005G028082P08LogY ^ 2) = N3.frac (9819359539742490849225) (4409708415565371281076169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P08LogH0 = N3.frac (128488056560738727706094081071844028876522116298479448247915837567823854999534955121477061348087946942122515280288988614513148) (128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373) := by simp only [q11EdgeS005G028082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P08LogH1 = N3.frac (29154862429640388106722489098751870879128974730648876935848233330989953559489346327182017181258864397) (87347699962675181282131985923326525839411797586849594290855117712639380794309236406665388699961012551) := by simp only [q11EdgeS005G028082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (87347699962675181282131985923326525839411797586849594290855117712639380794309236406665388699961012551 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (9819359539742490849225 : Int) * (29154862429640388106722489098751870879128974730648876935848233330989953559489346327182017181258864397 : Int) * (128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373 : Int) = (95427358842789759953276453978123889057803165176429675058573830428781471803060465985005970569955210927683622654562549180775 : Int) * 4409708415565371281076169 * 87347699962675181282131985923326525839411797586849594290855117712639380794309236406665388699961012551 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH1) = N3.frac (95427358842789759953276453978123889057803165176429675058573830428781471803060465985005970569955210927683622654562549180775) (128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373 + (95427358842789759953276453978123889057803165176429675058573830428781471803060465985005970569955210927683622654562549180775 : Int) * 1) * (128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373 : Int) = (128488056560738727706094081071844028876522116298479448247915837567823854999534955121477061348087946942122515280288988614513148 : Int) * 1 * 128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH1)) = N3.frac (128488056560738727706094081071844028876522116298479448247915837567823854999534955121477061348087946942122515280288988614513148) (128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (128488056560738727706094081071844028876522116298479448247915837567823854999534955121477061348087946942122515280288988614513148 : Int) * 128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373 = (128488056560738727706094081071844028876522116298479448247915837567823854999534955121477061348087946942122515280288988614513148 : Int) * 128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P08LogY ^ 2) * q11EdgeS005G028082P08LogH1)) = q11EdgeS005G028082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P08LogY ^ 2) 0 5 q11EdgeS005G028082P08LogH1 q11EdgeS005G028082P08LogH0 q11EdgeS005G028082P08LogH1_exact hBridge32
theorem q11EdgeS005G028082P08LogP0_exact : (q11EdgeS005G028082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P08LogP0 := by
  have hBridge1 : q11EdgeS005G028082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G028082P08LogP1_exact : (q11EdgeS005G028082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P08LogP1 := by
  have hBridge1 : q11EdgeS005G028082P08LogP1 = N3.frac (9819359539742490849225) (4409708415565371281076169) := by simp only [q11EdgeS005G028082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P08LogY = N3.frac (-99092681565) (2099930573987) := by simp only [q11EdgeS005G028082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-99092681565 : Int) * (-99092681565 : Int) * (4409708415565371281076169 : Int) = (9819359539742490849225 : Int) * 2099930573987 * 2099930573987 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) = N3.frac (9819359539742490849225) (4409708415565371281076169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P08LogY ^ 2) = (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) := pow_two q11EdgeS005G028082P08LogY
  have hBridge10 : (q11EdgeS005G028082P08LogY ^ 2) = N3.frac (9819359539742490849225) (4409708415565371281076169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (9819359539742490849225 : Int) * (4409708415565371281076169 : Int) = (9819359539742490849225 : Int) * 1 * 4409708415565371281076169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P08LogP0 * (q11EdgeS005G028082P08LogY ^ 2)) = N3.frac (9819359539742490849225) (4409708415565371281076169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9819359539742490849225 : Int) * 4409708415565371281076169 = (9819359539742490849225 : Int) * 4409708415565371281076169 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P08LogP0 * (q11EdgeS005G028082P08LogY ^ 2)) = q11EdgeS005G028082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P08LogY ^ 2) 0 q11EdgeS005G028082P08LogP0 q11EdgeS005G028082P08LogP1 q11EdgeS005G028082P08LogP0_exact hBridge19
theorem q11EdgeS005G028082P08LogP2_exact : (q11EdgeS005G028082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P08LogP2 := by
  have hBridge1 : q11EdgeS005G028082P08LogP2 = N3.frac (96419821770731861727466721675732861683100625) (19445528310308057216841470075989978491210779716561) := by simp only [q11EdgeS005G028082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P08LogP1 = N3.frac (9819359539742490849225) (4409708415565371281076169) := by simp only [q11EdgeS005G028082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P08LogY = N3.frac (-99092681565) (2099930573987) := by simp only [q11EdgeS005G028082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-99092681565 : Int) * (-99092681565 : Int) * (4409708415565371281076169 : Int) = (9819359539742490849225 : Int) * 2099930573987 * 2099930573987 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) = N3.frac (9819359539742490849225) (4409708415565371281076169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P08LogY ^ 2) = (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) := pow_two q11EdgeS005G028082P08LogY
  have hBridge10 : (q11EdgeS005G028082P08LogY ^ 2) = N3.frac (9819359539742490849225) (4409708415565371281076169) := hBridge9.trans hBridge8
  have hInt11 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19445528310308057216841470075989978491210779716561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9819359539742490849225 : Int) * (9819359539742490849225 : Int) * (19445528310308057216841470075989978491210779716561 : Int) = (96419821770731861727466721675732861683100625 : Int) * 4409708415565371281076169 * 4409708415565371281076169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P08LogP1 * (q11EdgeS005G028082P08LogY ^ 2)) = N3.frac (96419821770731861727466721675732861683100625) (19445528310308057216841470075989978491210779716561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19445528310308057216841470075989978491210779716561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19445528310308057216841470075989978491210779716561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (96419821770731861727466721675732861683100625 : Int) * 19445528310308057216841470075989978491210779716561 = (96419821770731861727466721675732861683100625 : Int) * 19445528310308057216841470075989978491210779716561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P08LogP1 * (q11EdgeS005G028082P08LogY ^ 2)) = q11EdgeS005G028082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P08LogY ^ 2) 1 q11EdgeS005G028082P08LogP1 q11EdgeS005G028082P08LogP2 q11EdgeS005G028082P08LogP1_exact hBridge19
theorem q11EdgeS005G028082P08LogP3_exact : (q11EdgeS005G028082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P08LogP3 := by
  have hBridge1 : q11EdgeS005G028082P08LogP3 = N3.frac (946780896724706612813503215055457581868663324735936720887378265625) (85749109835080114403409088574238508729296398271786723001872943364871734809) := by simp only [q11EdgeS005G028082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P08LogP2 = N3.frac (96419821770731861727466721675732861683100625) (19445528310308057216841470075989978491210779716561) := by simp only [q11EdgeS005G028082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P08LogY = N3.frac (-99092681565) (2099930573987) := by simp only [q11EdgeS005G028082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-99092681565 : Int) * (-99092681565 : Int) * (4409708415565371281076169 : Int) = (9819359539742490849225 : Int) * 2099930573987 * 2099930573987 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) = N3.frac (9819359539742490849225) (4409708415565371281076169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P08LogY ^ 2) = (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) := pow_two q11EdgeS005G028082P08LogY
  have hBridge10 : (q11EdgeS005G028082P08LogY ^ 2) = N3.frac (9819359539742490849225) (4409708415565371281076169) := hBridge9.trans hBridge8
  have hInt11 : (19445528310308057216841470075989978491210779716561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (85749109835080114403409088574238508729296398271786723001872943364871734809 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (96419821770731861727466721675732861683100625 : Int) * (9819359539742490849225 : Int) * (85749109835080114403409088574238508729296398271786723001872943364871734809 : Int) = (946780896724706612813503215055457581868663324735936720887378265625 : Int) * 19445528310308057216841470075989978491210779716561 * 4409708415565371281076169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P08LogP2 * (q11EdgeS005G028082P08LogY ^ 2)) = N3.frac (946780896724706612813503215055457581868663324735936720887378265625) (85749109835080114403409088574238508729296398271786723001872943364871734809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85749109835080114403409088574238508729296398271786723001872943364871734809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (85749109835080114403409088574238508729296398271786723001872943364871734809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (946780896724706612813503215055457581868663324735936720887378265625 : Int) * 85749109835080114403409088574238508729296398271786723001872943364871734809 = (946780896724706612813503215055457581868663324735936720887378265625 : Int) * 85749109835080114403409088574238508729296398271786723001872943364871734809 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P08LogP2 * (q11EdgeS005G028082P08LogY ^ 2)) = q11EdgeS005G028082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P08LogY ^ 2) 2 q11EdgeS005G028082P08LogP2 q11EdgeS005G028082P08LogP3 q11EdgeS005G028082P08LogP2_exact hBridge19
theorem q11EdgeS005G028082P08LogP4_exact : (q11EdgeS005G028082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P08LogP4 := by
  have hBridge1 : q11EdgeS005G028082P08LogP4 = N3.frac (9296782030299697887545786856748847089225727168357903690744655922033650830902713875390625) (378128571266992126762476129538210068568882240635712529397641202219218098676663361067815535497666721) := by simp only [q11EdgeS005G028082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P08LogP3 = N3.frac (946780896724706612813503215055457581868663324735936720887378265625) (85749109835080114403409088574238508729296398271786723001872943364871734809) := by simp only [q11EdgeS005G028082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P08LogY = N3.frac (-99092681565) (2099930573987) := by simp only [q11EdgeS005G028082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-99092681565 : Int) * (-99092681565 : Int) * (4409708415565371281076169 : Int) = (9819359539742490849225 : Int) * 2099930573987 * 2099930573987 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) = N3.frac (9819359539742490849225) (4409708415565371281076169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P08LogY ^ 2) = (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) := pow_two q11EdgeS005G028082P08LogY
  have hBridge10 : (q11EdgeS005G028082P08LogY ^ 2) = N3.frac (9819359539742490849225) (4409708415565371281076169) := hBridge9.trans hBridge8
  have hInt11 : (85749109835080114403409088574238508729296398271786723001872943364871734809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (378128571266992126762476129538210068568882240635712529397641202219218098676663361067815535497666721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (946780896724706612813503215055457581868663324735936720887378265625 : Int) * (9819359539742490849225 : Int) * (378128571266992126762476129538210068568882240635712529397641202219218098676663361067815535497666721 : Int) = (9296782030299697887545786856748847089225727168357903690744655922033650830902713875390625 : Int) * 85749109835080114403409088574238508729296398271786723001872943364871734809 * 4409708415565371281076169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P08LogP3 * (q11EdgeS005G028082P08LogY ^ 2)) = N3.frac (9296782030299697887545786856748847089225727168357903690744655922033650830902713875390625) (378128571266992126762476129538210068568882240635712529397641202219218098676663361067815535497666721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (378128571266992126762476129538210068568882240635712529397641202219218098676663361067815535497666721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (378128571266992126762476129538210068568882240635712529397641202219218098676663361067815535497666721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9296782030299697887545786856748847089225727168357903690744655922033650830902713875390625 : Int) * 378128571266992126762476129538210068568882240635712529397641202219218098676663361067815535497666721 = (9296782030299697887545786856748847089225727168357903690744655922033650830902713875390625 : Int) * 378128571266992126762476129538210068568882240635712529397641202219218098676663361067815535497666721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P08LogP3 * (q11EdgeS005G028082P08LogY ^ 2)) = q11EdgeS005G028082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P08LogY ^ 2) 3 q11EdgeS005G028082P08LogP3 q11EdgeS005G028082P08LogP4 q11EdgeS005G028082P08LogP3_exact hBridge19
theorem q11EdgeS005G028082P08LogP5_exact : (q11EdgeS005G028082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P08LogP5 := by
  have hBridge1 : q11EdgeS005G028082P08LogP5 = N3.frac (91288445318129901065627813836862428027179323092645520084709057601375730913601030267768673843617850984853515625) (1667436742881765427871958501530726038798237832900039202244899529057078876983531099421974745162571321184348463086161377471849) := by simp only [q11EdgeS005G028082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P08LogP4 = N3.frac (9296782030299697887545786856748847089225727168357903690744655922033650830902713875390625) (378128571266992126762476129538210068568882240635712529397641202219218098676663361067815535497666721) := by simp only [q11EdgeS005G028082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P08LogY = N3.frac (-99092681565) (2099930573987) := by simp only [q11EdgeS005G028082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-99092681565 : Int) * (-99092681565 : Int) * (4409708415565371281076169 : Int) = (9819359539742490849225 : Int) * 2099930573987 * 2099930573987 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) = N3.frac (9819359539742490849225) (4409708415565371281076169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P08LogY ^ 2) = (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) := pow_two q11EdgeS005G028082P08LogY
  have hBridge10 : (q11EdgeS005G028082P08LogY ^ 2) = N3.frac (9819359539742490849225) (4409708415565371281076169) := hBridge9.trans hBridge8
  have hInt11 : (378128571266992126762476129538210068568882240635712529397641202219218098676663361067815535497666721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1667436742881765427871958501530726038798237832900039202244899529057078876983531099421974745162571321184348463086161377471849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9296782030299697887545786856748847089225727168357903690744655922033650830902713875390625 : Int) * (9819359539742490849225 : Int) * (1667436742881765427871958501530726038798237832900039202244899529057078876983531099421974745162571321184348463086161377471849 : Int) = (91288445318129901065627813836862428027179323092645520084709057601375730913601030267768673843617850984853515625 : Int) * 378128571266992126762476129538210068568882240635712529397641202219218098676663361067815535497666721 * 4409708415565371281076169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P08LogP4 * (q11EdgeS005G028082P08LogY ^ 2)) = N3.frac (91288445318129901065627813836862428027179323092645520084709057601375730913601030267768673843617850984853515625) (1667436742881765427871958501530726038798237832900039202244899529057078876983531099421974745162571321184348463086161377471849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1667436742881765427871958501530726038798237832900039202244899529057078876983531099421974745162571321184348463086161377471849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1667436742881765427871958501530726038798237832900039202244899529057078876983531099421974745162571321184348463086161377471849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (91288445318129901065627813836862428027179323092645520084709057601375730913601030267768673843617850984853515625 : Int) * 1667436742881765427871958501530726038798237832900039202244899529057078876983531099421974745162571321184348463086161377471849 = (91288445318129901065627813836862428027179323092645520084709057601375730913601030267768673843617850984853515625 : Int) * 1667436742881765427871958501530726038798237832900039202244899529057078876983531099421974745162571321184348463086161377471849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P08LogP4 * (q11EdgeS005G028082P08LogY ^ 2)) = q11EdgeS005G028082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P08LogY ^ 2) 4 q11EdgeS005G028082P08LogP4 q11EdgeS005G028082P08LogP5 q11EdgeS005G028082P08LogP4_exact hBridge19
theorem q11EdgeS005G028082P08LogP6_exact : (q11EdgeS005G028082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P08LogP6 := by
  have hBridge1 : q11EdgeS005G028082P08LogP6 = N3.frac (896394066402839568958586984353794500432896427268727585373822998357356664985060369374386765818059231126801776194142686303633056640625) (7352909837508633204779589287496876467213052107429176019747802430330117747608116064562252704225370099598373079439508118974298870348128636529222266481) := by simp only [q11EdgeS005G028082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P08LogP5 = N3.frac (91288445318129901065627813836862428027179323092645520084709057601375730913601030267768673843617850984853515625) (1667436742881765427871958501530726038798237832900039202244899529057078876983531099421974745162571321184348463086161377471849) := by simp only [q11EdgeS005G028082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P08LogY = N3.frac (-99092681565) (2099930573987) := by simp only [q11EdgeS005G028082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-99092681565 : Int) * (-99092681565 : Int) * (4409708415565371281076169 : Int) = (9819359539742490849225 : Int) * 2099930573987 * 2099930573987 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) = N3.frac (9819359539742490849225) (4409708415565371281076169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P08LogY ^ 2) = (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) := pow_two q11EdgeS005G028082P08LogY
  have hBridge10 : (q11EdgeS005G028082P08LogY ^ 2) = N3.frac (9819359539742490849225) (4409708415565371281076169) := hBridge9.trans hBridge8
  have hInt11 : (1667436742881765427871958501530726038798237832900039202244899529057078876983531099421974745162571321184348463086161377471849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7352909837508633204779589287496876467213052107429176019747802430330117747608116064562252704225370099598373079439508118974298870348128636529222266481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (91288445318129901065627813836862428027179323092645520084709057601375730913601030267768673843617850984853515625 : Int) * (9819359539742490849225 : Int) * (7352909837508633204779589287496876467213052107429176019747802430330117747608116064562252704225370099598373079439508118974298870348128636529222266481 : Int) = (896394066402839568958586984353794500432896427268727585373822998357356664985060369374386765818059231126801776194142686303633056640625 : Int) * 1667436742881765427871958501530726038798237832900039202244899529057078876983531099421974745162571321184348463086161377471849 * 4409708415565371281076169 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P08LogP5 * (q11EdgeS005G028082P08LogY ^ 2)) = N3.frac (896394066402839568958586984353794500432896427268727585373822998357356664985060369374386765818059231126801776194142686303633056640625) (7352909837508633204779589287496876467213052107429176019747802430330117747608116064562252704225370099598373079439508118974298870348128636529222266481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7352909837508633204779589287496876467213052107429176019747802430330117747608116064562252704225370099598373079439508118974298870348128636529222266481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7352909837508633204779589287496876467213052107429176019747802430330117747608116064562252704225370099598373079439508118974298870348128636529222266481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (896394066402839568958586984353794500432896427268727585373822998357356664985060369374386765818059231126801776194142686303633056640625 : Int) * 7352909837508633204779589287496876467213052107429176019747802430330117747608116064562252704225370099598373079439508118974298870348128636529222266481 = (896394066402839568958586984353794500432896427268727585373822998357356664985060369374386765818059231126801776194142686303633056640625 : Int) * 7352909837508633204779589287496876467213052107429176019747802430330117747608116064562252704225370099598373079439508118974298870348128636529222266481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P08LogP5 * (q11EdgeS005G028082P08LogY ^ 2)) = q11EdgeS005G028082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P08LogY ^ 2) 5 q11EdgeS005G028082P08LogP5 q11EdgeS005G028082P08LogP6 q11EdgeS005G028082P08LogP5_exact hBridge19
def q11EdgeS005G028082P08LogPositive : QI := ⟨((658277537407 : Rat) / 1099511627776), ((658277537409 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P08LogPositive_exact : logPos q11EdgeS005G028082P08LogArgument q11EdgeS005G028082P08LogK = q11EdgeS005G028082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G028082P08LogArgument q11EdgeS005G028082P08LogK q11EdgeS005G028082P08LogDown q11EdgeS005G028082P08LogUp q11EdgeS005G028082P08LogY q11EdgeS005G028082P08LogH0 q11EdgeS005G028082P08LogP6 q11EdgeS005G028082P08LogPositive
    q11EdgeS005G028082P08LogDown_exact q11EdgeS005G028082P08LogUp_exact q11EdgeS005G028082P08LogY_exact q11EdgeS005G028082P08LogH0_exact q11EdgeS005G028082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P08LogDown = N3.frac (1000418946211) (1099511627776) := by simp only [q11EdgeS005G028082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P08LogUp = N3.frac (250104736553) (274877906944) := by simp only [q11EdgeS005G028082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P08LogY = N3.frac (-99092681565) (2099930573987) := by simp only [q11EdgeS005G028082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G028082P08LogH0 = N3.frac (128488056560738727706094081071844028876522116298479448247915837567823854999534955121477061348087946942122515280288988614513148) (128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373) := by simp only [q11EdgeS005G028082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P08LogP6 = N3.frac (896394066402839568958586984353794500432896427268727585373822998357356664985060369374386765818059231126801776194142686303633056640625) (7352909837508633204779589287496876467213052107429176019747802430330117747608116064562252704225370099598373079439508118974298870348128636529222266481) := by simp only [q11EdgeS005G028082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1000418946211 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G028082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2099930573987 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-99092681565 : Int) * 1 < (0 : Int) * 2099930573987 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G028082P08LogY) = N3.frac (99092681565) (2099930573987) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-99092681565) (2099930573987))
  have hInt18 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (269615607535637394679883193732717170055323141117695710236899875418690277589276106506154449470829746351507482656144098997984723995822781151 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-99092681565 : Int) * (128488056560738727706094081071844028876522116298479448247915837567823854999534955121477061348087946942122515280288988614513148 : Int) * (269615607535637394679883193732717170055323141117695710236899875418690277589276106506154449470829746351507482656144098997984723995822781151 : Int) = (-12732226073678991825743223685583534240807870775045120458927621267028633353479650530939092332618048547950361891886523469953861912269716620 : Int) * 2099930573987 * 128392629201895937946140804617865904987464313133303018572857263737395073527731894655492055377517991731194831657634426065332373 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogH0) = N3.frac (-12732226073678991825743223685583534240807870775045120458927621267028633353479650530939092332618048547950361891886523469953861912269716620) (269615607535637394679883193732717170055323141117695710236899875418690277589276106506154449470829746351507482656144098997984723995822781151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (269615607535637394679883193732717170055323141117695710236899875418690277589276106506154449470829746351507482656144098997984723995822781151 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (269615607535637394679883193732717170055323141117695710236899875418690277589276106506154449470829746351507482656144098997984723995822781151 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-12732226073678991825743223685583534240807870775045120458927621267028633353479650530939092332618048547950361891886523469953861912269716620 : Int) * (269615607535637394679883193732717170055323141117695710236899875418690277589276106506154449470829746351507482656144098997984723995822781151 : Int) = (-25464452147357983651486447371167068481615741550090240917855242534057266706959301061878184665236097095900723783773046939907723824539433240 : Int) * 1 * 269615607535637394679883193732717170055323141117695710236899875418690277589276106506154449470829746351507482656144098997984723995822781151 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogH0)) = N3.frac (-25464452147357983651486447371167068481615741550090240917855242534057266706959301061878184665236097095900723783773046939907723824539433240) (269615607535637394679883193732717170055323141117695710236899875418690277589276106506154449470829746351507482656144098997984723995822781151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7352909837508633204779589287496876467213052107429176019747802430330117747608116064562252704225370099598373079439508118974298870348128636529222266481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15440600175554163027780650244315432162264337298171889586099458804504997739628006763795926871077724373457118938878775032522646112511031462218121409550147400629747 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (99092681565 : Int) * (896394066402839568958586984353794500432896427268727585373822998357356664985060369374386765818059231126801776194142686303633056640625 : Int) * (15440600175554163027780650244315432162264337298171889586099458804504997739628006763795926871077724373457118938878775032522646112511031462218121409550147400629747 : Int) = (88826091778812046418595118712924195730845260317966205300179593862899062078494972664717386052359170116356904545282578832059597384297061767578125 : Int) * 2099930573987 * 7352909837508633204779589287496876467213052107429176019747802430330117747608116064562252704225370099598373079439508118974298870348128636529222266481 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G028082P08LogY) * q11EdgeS005G028082P08LogP6) = N3.frac (88826091778812046418595118712924195730845260317966205300179593862899062078494972664717386052359170116356904545282578832059597384297061767578125) (15440600175554163027780650244315432162264337298171889586099458804504997739628006763795926871077724373457118938878775032522646112511031462218121409550147400629747) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2099930573987 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-99092681565 : Int) * (-99092681565 : Int) * (4409708415565371281076169 : Int) = (9819359539742490849225 : Int) * 2099930573987 * 2099930573987 := by decide +kernel
  have hBridge37 : (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) = N3.frac (9819359539742490849225) (4409708415565371281076169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G028082P08LogY ^ 2) = (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogY) := pow_two q11EdgeS005G028082P08LogY
  have hBridge39 : (q11EdgeS005G028082P08LogY ^ 2) = N3.frac (9819359539742490849225) (4409708415565371281076169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4409708415565371281076169 - (9819359539742490849225 : Int) * 1) * (4409708415565371281076169 : Int) = (4399889056025628790226944 : Int) * 1 * 4409708415565371281076169 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G028082P08LogY ^ 2)) = N3.frac (4399889056025628790226944) (4409708415565371281076169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15440600175554163027780650244315432162264337298171889586099458804504997739628006763795926871077724373457118938878775032522646112511031462218121409550147400629747 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4409708415565371281076169 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (15406217674412363956932618184465916911229139469435232389822908737686174839490815383183322971627186169081037975540029477306922423782802231419006903816142110851072 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4399889056025628790226944 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (88826091778812046418595118712924195730845260317966205300179593862899062078494972664717386052359170116356904545282578832059597384297061767578125 : Int) * 4409708415565371281076169 * (15406217674412363956932618184465916911229139469435232389822908737686174839490815383183322971627186169081037975540029477306922423782802231419006903816142110851072 : Int) = (88826091778812046418595118712924195730845260317966205300179593862899062078494972664717386052359170116356904545282578832059597384297061767578125 : Int) * 15440600175554163027780650244315432162264337298171889586099458804504997739628006763795926871077724373457118938878775032522646112511031462218121409550147400629747 * (4399889056025628790226944 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G028082P08LogY) * q11EdgeS005G028082P08LogP6) / ((1 : Rat) - (q11EdgeS005G028082P08LogY ^ 2))) = N3.frac (88826091778812046418595118712924195730845260317966205300179593862899062078494972664717386052359170116356904545282578832059597384297061767578125) (15406217674412363956932618184465916911229139469435232389822908737686174839490815383183322971627186169081037975540029477306922423782802231419006903816142110851072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (15406217674412363956932618184465916911229139469435232389822908737686174839490815383183322971627186169081037975540029477306922423782802231419006903816142110851072 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (7703108837206181978466309092232958455614569734717616194911454368843087419745407691591661485813593084540518987770014738653461211891401115709503451908071055425536 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (88826091778812046418595118712924195730845260317966205300179593862899062078494972664717386052359170116356904545282578832059597384297061767578125 : Int) * (7703108837206181978466309092232958455614569734717616194911454368843087419745407691591661485813593084540518987770014738653461211891401115709503451908071055425536 : Int) = (88826091778812046418595118712924195730845260317966205300179593862899062078494972664717386052359170116356904545282578832059597384297061767578125 : Int) * 1 * 15406217674412363956932618184465916911229139469435232389822908737686174839490815383183322971627186169081037975540029477306922423782802231419006903816142110851072 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G028082P08LogY) * q11EdgeS005G028082P08LogP6) / ((1 : Rat) - (q11EdgeS005G028082P08LogY ^ 2)))) = N3.frac (88826091778812046418595118712924195730845260317966205300179593862899062078494972664717386052359170116356904545282578832059597384297061767578125) (7703108837206181978466309092232958455614569734717616194911454368843087419745407691591661485813593084540518987770014738653461211891401115709503451908071055425536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G028082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G028082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G028082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G028082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((250104736553 : Int) * 1099511627776 - (1000418946211 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G028082P08LogUp - q11EdgeS005G028082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1000418946211 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1000418946211 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1000418946211 : Int) = (1 : Int) * 1099511627776 * (1000418946211 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082P08LogUp - q11EdgeS005G028082P08LogDown) / q11EdgeS005G028082P08LogDown) = N3.frac (1) (1000418946211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (269615607535637394679883193732717170055323141117695710236899875418690277589276106506154449470829746351507482656144098997984723995822781151 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7703108837206181978466309092232958455614569734717616194911454368843087419745407691591661485813593084540518987770014738653461211891401115709503451908071055425536 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-25464452147357983651486447371167068481615741550090240917855242534057266706959301061878184665236097095900723783773046939907723824539433240 : Int) * 7703108837206181978466309092232958455614569734717616194911454368843087419745407691591661485813593084540518987770014738653461211891401115709503451908071055425536 - (88826091778812046418595118712924195730845260317966205300179593862899062078494972664717386052359170116356904545282578832059597384297061767578125 : Int) * 269615607535637394679883193732717170055323141117695710236899875418690277589276106506154449470829746351507482656144098997984723995822781151) * (593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272 : Int) = (-56020382160424364181974481651865246306418276699562878633709052850248345092523502182039153701475471127718934037785963933836001182523142364152077539305384472124905 : Int) * 269615607535637394679883193732717170055323141117695710236899875418690277589276106506154449470829746351507482656144098997984723995822781151 * 7703108837206181978466309092232958455614569734717616194911454368843087419745407691591661485813593084540518987770014738653461211891401115709503451908071055425536 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P08LogY) * q11EdgeS005G028082P08LogP6) / ((1 : Rat) - (q11EdgeS005G028082P08LogY ^ 2))))) = N3.frac (-56020382160424364181974481651865246306418276699562878633709052850248345092523502182039153701475471127718934037785963933836001182523142364152077539305384472124905) (593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G028082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (282830896599233633204415226031273747006569800173404906753626816940745225582311817289618460849593480830011349705834929884107834489649718241516001604519591936000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-56020382160424364181974481651865246306418276699562878633709052850248345092523502182039153701475471127718934037785963933836001182523142364152077539305384472124905 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272) * (282830896599233633204415226031273747006569800173404906753626816940745225582311817289618460849593480830011349705834929884107834489649718241516001604519591936000000000000000000000 : Int) = (169330838722170422908914281628497222463007253272913431059748996218983009381348847802618148871783657591142592136434842254396471270671290506850420175384373482831755710121736733187 : Int) * 593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P08LogY) * q11EdgeS005G028082P08LogP6) / ((1 : Rat) - (q11EdgeS005G028082P08LogY ^ 2))))) + ((q11EdgeS005G028082P08LogK : Rat) * L2.lo)) = N3.frac (169330838722170422908914281628497222463007253272913431059748996218983009381348847802618148871783657591142592136434842254396471270671290506850420175384373482831755710121736733187) (282830896599233633204415226031273747006569800173404906753626816940745225582311817289618460849593480830011349705834929884107834489649718241516001604519591936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (269615607535637394679883193732717170055323141117695710236899875418690277589276106506154449470829746351507482656144098997984723995822781151 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7703108837206181978466309092232958455614569734717616194911454368843087419745407691591661485813593084540518987770014738653461211891401115709503451908071055425536 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-25464452147357983651486447371167068481615741550090240917855242534057266706959301061878184665236097095900723783773046939907723824539433240 : Int) * 7703108837206181978466309092232958455614569734717616194911454368843087419745407691591661485813593084540518987770014738653461211891401115709503451908071055425536 + (88826091778812046418595118712924195730845260317966205300179593862899062078494972664717386052359170116356904545282578832059597384297061767578125 : Int) * 269615607535637394679883193732717170055323141117695710236899875418690277589276106506154449470829746351507482656144098997984723995822781151) * (593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272 : Int) = (-56020382160424350502756347714810097842769994909236736083538963883452728864866047295583593613249680761241481974473766014872701209006002226974080357557872265093655 : Int) * 269615607535637394679883193732717170055323141117695710236899875418690277589276106506154449470829746351507482656144098997984723995822781151 * 7703108837206181978466309092232958455614569734717616194911454368843087419745407691591661485813593084540518987770014738653461211891401115709503451908071055425536 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P08LogY) * q11EdgeS005G028082P08LogP6) / ((1 : Rat) - (q11EdgeS005G028082P08LogY ^ 2))))) = N3.frac (-56020382160424350502756347714810097842769994909236736083538963883452728864866047295583593613249680761241481974473766014872701209006002226974080357557872265093655) (593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1000418946211 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-56020382160424350502756347714810097842769994909236736083538963883452728864866047295583593613249680761241481974473766014872701209006002226974080357557872265093655 : Int) * 1000418946211 + (1 : Int) * 593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272) * (593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272 : Int) = (-56020382159831459511725700027301749577204784075006830981810965950731076447662975782291253083197509915442007661993151636219299036252220078125621971302353423393303 : Int) * 593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272 * 1000418946211 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P08LogY) * q11EdgeS005G028082P08LogP6) / ((1 : Rat) - (q11EdgeS005G028082P08LogY ^ 2))))) + ((q11EdgeS005G028082P08LogUp - q11EdgeS005G028082P08LogDown) / q11EdgeS005G028082P08LogDown)) = N3.frac (-56020382159831459511725700027301749577204784075006830981810965950731076447662975782291253083197509915442007661993151636219299036252220078125621971302353423393303) (593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G028082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (282830896599233633204415226031273747006569800173404906753626816940745225582311817289618460849593480830011349705834929884107834489649718241516001604519591936000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-56020382159831459511725700027301749577204784075006830981810965950731076447662975782291253083197509915442007661993151636219299036252220078125621971302353423393303 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272) * (282830896599233633204415226031273747006569800173404906753626816940745225582311817289618460849593480830011349705834929884107834489649718241516001604519591936000000000000000000000 : Int) = (169330838722453141887243902469060220634601586170413462270162170261251059142104724527885949369600867600016285750536471018132396043090844941103527285082988048986823995966978981373 : Int) * 593139380464876012341905800101937801082321869573256447008181986400917731320396392252557934407646667509619962058291134876316513315637885909631765796921471267766272 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P08LogY) * q11EdgeS005G028082P08LogP6) / ((1 : Rat) - (q11EdgeS005G028082P08LogY ^ 2))))) + ((q11EdgeS005G028082P08LogUp - q11EdgeS005G028082P08LogDown) / q11EdgeS005G028082P08LogDown)) + ((q11EdgeS005G028082P08LogK : Rat) * L2.hi)) = N3.frac (169330838722453141887243902469060220634601586170413462270162170261251059142104724527885949369600867600016285750536471018132396043090844941103527285082988048986823995966978981373) (282830896599233633204415226031273747006569800173404906753626816940745225582311817289618460849593480830011349705834929884107834489649718241516001604519591936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (282830896599233633204415226031273747006569800173404906753626816940745225582311817289618460849593480830011349705834929884107834489649718241516001604519591936000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (658277537407 : Int) * 282830896599233633204415226031273747006569800173404906753626816940745225582311817289618460849593480830011349705834929884107834489649718241516001604519591936000000000000000000000 ≤ (169330838722170422908914281628497222463007253272913431059748996218983009381348847802618148871783657591142592136434842254396471270671290506850420175384373482831755710121736733187 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (169330838722170422908914281628497222463007253272913431059748996218983009381348847802618148871783657591142592136434842254396471270671290506850420175384373482831755710121736733187 : Int) * 1099511627776 < ((658277537407 : Int)+1) * 282830896599233633204415226031273747006569800173404906753626816940745225582311817289618460849593480830011349705834929884107834489649718241516001604519591936000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P08LogY) * q11EdgeS005G028082P08LogP6) / ((1 : Rat) - (q11EdgeS005G028082P08LogY ^ 2))))) + ((q11EdgeS005G028082P08LogK : Rat) * L2.lo))) = N3.frac (658277537407) 1099511627776 := root129_rdn_cert (658277537407 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (282830896599233633204415226031273747006569800173404906753626816940745225582311817289618460849593480830011349705834929884107834489649718241516001604519591936000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((658277537409 : Int)-1) * 282830896599233633204415226031273747006569800173404906753626816940745225582311817289618460849593480830011349705834929884107834489649718241516001604519591936000000000000000000000 < (169330838722453141887243902469060220634601586170413462270162170261251059142104724527885949369600867600016285750536471018132396043090844941103527285082988048986823995966978981373 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (169330838722453141887243902469060220634601586170413462270162170261251059142104724527885949369600867600016285750536471018132396043090844941103527285082988048986823995966978981373 : Int) * 1099511627776 ≤ (658277537409 : Int) * 282830896599233633204415226031273747006569800173404906753626816940745225582311817289618460849593480830011349705834929884107834489649718241516001604519591936000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P08LogY) * q11EdgeS005G028082P08LogP6) / ((1 : Rat) - (q11EdgeS005G028082P08LogY ^ 2))))) + ((q11EdgeS005G028082P08LogUp - q11EdgeS005G028082P08LogDown) / q11EdgeS005G028082P08LogDown)) + ((q11EdgeS005G028082P08LogK : Rat) * L2.hi))) = N3.frac (658277537409) 1099511627776 := root129_rup_cert (658277537409 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G028082P08LogPositive.lo = N3.frac (658277537407) (1099511627776) := by simp only [q11EdgeS005G028082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G028082P08LogPositive.hi = N3.frac (658277537409) (1099511627776) := by simp only [q11EdgeS005G028082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (658277537407 : Int) * 1099511627776 = (658277537407 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082P08LogY) * q11EdgeS005G028082P08LogP6) / ((1 : Rat) - (q11EdgeS005G028082P08LogY ^ 2))))) + ((q11EdgeS005G028082P08LogK : Rat) * L2.lo))) = q11EdgeS005G028082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (658277537409 : Int) * 1099511627776 = (658277537409 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G028082P08LogY * q11EdgeS005G028082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082P08LogY) * q11EdgeS005G028082P08LogP6) / ((1 : Rat) - (q11EdgeS005G028082P08LogY ^ 2))))) + ((q11EdgeS005G028082P08LogUp - q11EdgeS005G028082P08LogDown) / q11EdgeS005G028082P08LogDown)) + ((q11EdgeS005G028082P08LogK : Rat) * L2.hi))) = q11EdgeS005G028082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G028082P08LogValue : QI := ⟨((658277537407 : Rat) / 1099511627776), ((658277537409 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P08LogValue_exact : logI q11EdgeS005G028082P08LogArgument = q11EdgeS005G028082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G028082P08LogArgument q11EdgeS005G028082P08LogK q11EdgeS005G028082P08LogPositive q11EdgeS005G028082P08LogValue q11EdgeS005G028082P08LogK_exact q11EdgeS005G028082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P08LogArgument = N3.frac (472507269372507197239206048246377555152307921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (259654837031674863180278301880710348025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 259654837031674863180278301880710348025000000 < (472507269372507197239206048246377555152307921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G028082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P08LogPositive.lo = N3.frac (658277537407) (1099511627776) := by simp only [q11EdgeS005G028082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G028082P08LogPositive.hi = N3.frac (658277537409) (1099511627776) := by simp only [q11EdgeS005G028082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G028082P08LogValue.lo = N3.frac (658277537407) (1099511627776) := by simp only [q11EdgeS005G028082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G028082P08LogValue.hi = N3.frac (658277537409) (1099511627776) := by simp only [q11EdgeS005G028082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (658277537407 : Int) * 1099511627776 = (658277537407 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082P08LogPositive.lo = q11EdgeS005G028082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (658277537409 : Int) * 1099511627776 = (658277537409 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G028082P08LogPositive.hi = q11EdgeS005G028082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G028082P08AtanMagnitude : Rat := ((2766686458801632383023 : Rat) / 1410124652675000000000)
def q11EdgeS005G028082P08AtanReduced : Rat := ((1410124652675000000000 : Rat) / 2766686458801632383023)
def q11EdgeS005G028082P08AtanRatio : Rat := ((53562846548367616977 : Rat) / 6943497570278264766046)
def q11EdgeS005G028082P08AtanDown : Rat := ((4240872269 : Rat) / 549755813888)
def q11EdgeS005G028082P08AtanUp : Rat := ((8481744539 : Rat) / 1099511627776)
def q11EdgeS005G028082P08AtanIndex : Nat := 2
theorem q11EdgeS005G028082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G028082P08AtanArgument = q11EdgeS005G028082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G028082P08AtanArgument = N3.frac (-2766686458801632383023) (1410124652675000000000) := by simp only [q11EdgeS005G028082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1410124652675000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-2766686458801632383023 : Int) * 1 < (0 : Int) * 1410124652675000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G028082P08AtanArgument) = N3.frac (2766686458801632383023) (1410124652675000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-2766686458801632383023) (1410124652675000000000))
  have hBridge8 : q11EdgeS005G028082P08AtanMagnitude = N3.frac (2766686458801632383023) (1410124652675000000000) := by simp only [q11EdgeS005G028082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2766686458801632383023 : Int) * 1410124652675000000000 = (2766686458801632383023 : Int) * 1410124652675000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G028082P08AtanArgument) = q11EdgeS005G028082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G028082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082P08AtanMagnitude = q11EdgeS005G028082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G028082P08AtanMagnitude = N3.frac (2766686458801632383023) (1410124652675000000000) := by simp only [q11EdgeS005G028082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1410124652675000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1410124652675000000000 < (2766686458801632383023 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G028082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1410124652675000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2766686458801632383023 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2766686458801632383023 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1410124652675000000000 * (2766686458801632383023 : Int) = (1410124652675000000000 : Int) * 1 * (2766686458801632383023 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G028082P08AtanMagnitude) = N3.frac (1410124652675000000000) (2766686458801632383023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G028082P08AtanReduced = N3.frac (1410124652675000000000) (2766686458801632383023) := by simp only [q11EdgeS005G028082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2766686458801632383023 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2766686458801632383023 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1410124652675000000000 : Int) * 2766686458801632383023 = (1410124652675000000000 : Int) * 2766686458801632383023 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G028082P08AtanMagnitude) = q11EdgeS005G028082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G028082P08AtanIndex_exact : atIdx q11EdgeS005G028082P08AtanReduced = q11EdgeS005G028082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G028082P08AtanReduced = N3.frac (1410124652675000000000) (2766686458801632383023) := by simp only [q11EdgeS005G028082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2766686458801632383023 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2766686458801632383023 ≤ (1410124652675000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2766686458801632383023 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2766686458801632383023 ≤ (1410124652675000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2766686458801632383023 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (1410124652675000000000 : Int) * 8 < (5 : Int) * 2766686458801632383023 := by decide +kernel
  have hBridge37 : q11EdgeS005G028082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G028082P08AtanIndex]
theorem q11EdgeS005G028082P08AtanRatio_exact : (q11EdgeS005G028082P08AtanReduced - (q11EdgeS005G028082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082P08AtanReduced * ((q11EdgeS005G028082P08AtanIndex : Rat) / 4)) = q11EdgeS005G028082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G028082P08AtanReduced = N3.frac (1410124652675000000000) (2766686458801632383023) := by simp only [q11EdgeS005G028082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G028082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G028082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G028082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G028082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2766686458801632383023 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5533372917603264766046 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1410124652675000000000 : Int) * 2 - (1 : Int) * 2766686458801632383023) * (5533372917603264766046 : Int) = (53562846548367616977 : Int) * 2766686458801632383023 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082P08AtanReduced - ((q11EdgeS005G028082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (53562846548367616977) (5533372917603264766046) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2766686458801632383023 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2766686458801632383023 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1410124652675000000000 : Int) * (1 : Int) * (2766686458801632383023 : Int) = (705062326337500000000 : Int) * 2766686458801632383023 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P08AtanReduced * ((q11EdgeS005G028082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (705062326337500000000) (2766686458801632383023) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2766686458801632383023 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2766686458801632383023 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2766686458801632383023 + (705062326337500000000 : Int) * 1) * (2766686458801632383023 : Int) = (3471748785139132383023 : Int) * 1 * 2766686458801632383023 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G028082P08AtanReduced * ((q11EdgeS005G028082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3471748785139132383023) (2766686458801632383023) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5533372917603264766046 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2766686458801632383023 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6943497570278264766046 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3471748785139132383023 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (53562846548367616977 : Int) * 2766686458801632383023 * (6943497570278264766046 : Int) = (53562846548367616977 : Int) * 5533372917603264766046 * (3471748785139132383023 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G028082P08AtanReduced - ((q11EdgeS005G028082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P08AtanReduced * ((q11EdgeS005G028082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (53562846548367616977) (6943497570278264766046) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G028082P08AtanRatio = N3.frac (53562846548367616977) (6943497570278264766046) := by simp only [q11EdgeS005G028082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6943497570278264766046 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6943497570278264766046 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (53562846548367616977 : Int) * 6943497570278264766046 = (53562846548367616977 : Int) * 6943497570278264766046 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082P08AtanReduced - ((q11EdgeS005G028082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P08AtanReduced * ((q11EdgeS005G028082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082P08AtanDown_exact : rdn q11EdgeS005G028082P08AtanRatio = q11EdgeS005G028082P08AtanDown := by
  have hBridge1 : q11EdgeS005G028082P08AtanRatio = N3.frac (53562846548367616977) (6943497570278264766046) := by simp only [q11EdgeS005G028082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6943497570278264766046 : Nat) := by decide +kernel
  have hInt3 : (8481744538 : Int) * 6943497570278264766046 ≤ (53562846548367616977 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (53562846548367616977 : Int) * 1099511627776 < ((8481744538 : Int)+1) * 6943497570278264766046 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G028082P08AtanRatio) = N3.frac (8481744538) 1099511627776 := root129_rdn_cert (8481744538 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P08AtanDown = N3.frac (4240872269) (549755813888) := by simp only [q11EdgeS005G028082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8481744538 : Int) * 549755813888 = (4240872269 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G028082P08AtanRatio) = q11EdgeS005G028082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G028082P08AtanUp_exact : rup q11EdgeS005G028082P08AtanRatio = q11EdgeS005G028082P08AtanUp := by
  have hBridge1 : q11EdgeS005G028082P08AtanRatio = N3.frac (53562846548367616977) (6943497570278264766046) := by simp only [q11EdgeS005G028082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6943497570278264766046 : Nat) := by decide +kernel
  have hInt3 : ((8481744539 : Int)-1) * 6943497570278264766046 < (53562846548367616977 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (53562846548367616977 : Int) * 1099511627776 ≤ (8481744539 : Int) * 6943497570278264766046 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G028082P08AtanRatio) = N3.frac (8481744539) 1099511627776 := root129_rup_cert (8481744539 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P08AtanUp = N3.frac (8481744539) (1099511627776) := by simp only [q11EdgeS005G028082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8481744539 : Int) * 1099511627776 = (8481744539 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G028082P08AtanRatio) = q11EdgeS005G028082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G028082P08AtanH0 : Rat := ((8737615579368526028659203260949909840242311695904892967704620601702960599936676274485688551488462654304621919761327022637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G028082P08AtanH1 : Rat := ((9636628691830705581528619013435705655762211933161469822969308439214241612492920194723186542694043 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G028082P08AtanH2 : Rat := ((19130827715551386442450702412098905235827478646112523394366849184634762717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G028082P08AtanH3 : Rat := ((9042622857699590944620703231211897065227182310319 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G028082P08AtanH4 : Rat := ((3324384138961812471566735 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G028082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P08AtanP1 : Rat := ((17984997601973208361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G028082P08AtanP2 : Rat := ((323460138742982055277663418435920306321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G028082P08AtanP3 : Rat := ((5817429819626453531229716135724672096776049320762278349881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G028082P08AtanP4 : Rat := ((104626461355629200815295609754289952411972748546733107957418243818994472555041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G028082P08AtanP5 : Rat := ((1881706656583933731481780518185930697687202183595995178391272385137923733993254716759991933897801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G028082P08AtanP6 : Rat := ((33842489706279071666979640800530498189322047827931683364347680439769179224634287747212964831884812544537300252714161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G028082P08AtanH6_exact : hsum (-q11EdgeS005G028082P08AtanDown ^ 2) 6 0 = q11EdgeS005G028082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G028082P08AtanDown = N3.frac (4240872269) (549755813888) := by simp only [q11EdgeS005G028082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4240872269 : Int) * (4240872269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17984997601973208361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P08AtanDown ^ 2) = (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) := pow_two q11EdgeS005G028082P08AtanDown
  have hBridge8 : (q11EdgeS005G028082P08AtanDown ^ 2) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P08AtanDown ^ 2)) = N3.frac (-17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G028082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G028082P08AtanH5_exact : hsum (-q11EdgeS005G028082P08AtanDown ^ 2) 5 1 = q11EdgeS005G028082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G028082P08AtanDown = N3.frac (4240872269) (549755813888) := by simp only [q11EdgeS005G028082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4240872269 : Int) * (4240872269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17984997601973208361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P08AtanDown ^ 2) = (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) := pow_two q11EdgeS005G028082P08AtanDown
  have hBridge8 : (q11EdgeS005G028082P08AtanDown ^ 2) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P08AtanDown ^ 2)) = N3.frac (-17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-17984997601973208361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH6)) = q11EdgeS005G028082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P08AtanDown ^ 2) 5 0 q11EdgeS005G028082P08AtanH6 q11EdgeS005G028082P08AtanH5 q11EdgeS005G028082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bf678df7bfb5985b : q11EdgeS005G028082P08AtanH4 = N3.frac (3324384138961812471566735) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P08AtanH4_exact : hsum (-q11EdgeS005G028082P08AtanDown ^ 2) 4 2 = q11EdgeS005G028082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G028082P08AtanDown = N3.frac (4240872269) (549755813888) := by simp only [q11EdgeS005G028082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4240872269 : Int) * (4240872269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17984997601973208361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P08AtanDown ^ 2) = (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) := pow_two q11EdgeS005G028082P08AtanDown
  have hBridge8 : (q11EdgeS005G028082P08AtanDown ^ 2) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P08AtanDown ^ 2)) = N3.frac (-17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P08AtanH4 = N3.frac (3324384138961812471566735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bf678df7bfb5985b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17984997601973208361 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-17984997601973208361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH5) = N3.frac (-17984997601973208361) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-17984997601973208361 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324384138961812471566735 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH5)) = N3.frac (3324384138961812471566735) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324384138961812471566735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324384138961812471566735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH5)) = q11EdgeS005G028082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P08AtanDown ^ 2) 4 1 q11EdgeS005G028082P08AtanH5 q11EdgeS005G028082P08AtanH4 q11EdgeS005G028082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b79003e673ed2848 : q11EdgeS005G028082P08AtanH3 = N3.frac (9042622857699590944620703231211897065227182310319) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P08AtanH3_exact : hsum (-q11EdgeS005G028082P08AtanDown ^ 2) 3 3 = q11EdgeS005G028082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G028082P08AtanDown = N3.frac (4240872269) (549755813888) := by simp only [q11EdgeS005G028082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4240872269 : Int) * (4240872269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17984997601973208361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P08AtanDown ^ 2) = (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) := pow_two q11EdgeS005G028082P08AtanDown
  have hBridge8 : (q11EdgeS005G028082P08AtanDown ^ 2) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P08AtanDown ^ 2)) = N3.frac (-17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P08AtanH3 = N3.frac (9042622857699590944620703231211897065227182310319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b79003e673ed2848
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P08AtanH4 = N3.frac (3324384138961812471566735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bf678df7bfb5985b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17984997601973208361 : Int) * (3324384138961812471566735 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-59789040767265966370953031443445556271471335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH4) = N3.frac (-59789040767265966370953031443445556271471335) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-59789040767265966370953031443445556271471335 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042622857699590944620703231211897065227182310319 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH4)) = N3.frac (9042622857699590944620703231211897065227182310319) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042622857699590944620703231211897065227182310319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042622857699590944620703231211897065227182310319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH4)) = q11EdgeS005G028082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P08AtanDown ^ 2) 3 2 q11EdgeS005G028082P08AtanH4 q11EdgeS005G028082P08AtanH3 q11EdgeS005G028082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e5970fc51df00607 : q11EdgeS005G028082P08AtanH2 = N3.frac (19130827715551386442450702412098905235827478646112523394366849184634762717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P08AtanH2_exact : hsum (-q11EdgeS005G028082P08AtanDown ^ 2) 2 4 = q11EdgeS005G028082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G028082P08AtanDown = N3.frac (4240872269) (549755813888) := by simp only [q11EdgeS005G028082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4240872269 : Int) * (4240872269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17984997601973208361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P08AtanDown ^ 2) = (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) := pow_two q11EdgeS005G028082P08AtanDown
  have hBridge8 : (q11EdgeS005G028082P08AtanDown ^ 2) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P08AtanDown ^ 2)) = N3.frac (-17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P08AtanH2 = N3.frac (19130827715551386442450702412098905235827478646112523394366849184634762717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e5970fc51df00607
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P08AtanH3 = N3.frac (9042622857699590944620703231211897065227182310319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b79003e673ed2848
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17984997601973208361 : Int) * (9042622857699590944620703231211897065227182310319 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-162631550411275263688167626601863673399084948757627308733592747377159 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH3) = N3.frac (-162631550411275263688167626601863673399084948757627308733592747377159) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-162631550411275263688167626601863673399084948757627308733592747377159 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130827715551386442450702412098905235827478646112523394366849184634762717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH3)) = N3.frac (19130827715551386442450702412098905235827478646112523394366849184634762717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130827715551386442450702412098905235827478646112523394366849184634762717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130827715551386442450702412098905235827478646112523394366849184634762717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH3)) = q11EdgeS005G028082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P08AtanDown ^ 2) 2 3 q11EdgeS005G028082P08AtanH3 q11EdgeS005G028082P08AtanH2 q11EdgeS005G028082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3e269cf85b850619 : q11EdgeS005G028082P08AtanH1 = N3.frac (9636628691830705581528619013435705655762211933161469822969308439214241612492920194723186542694043) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P08AtanH1_exact : hsum (-q11EdgeS005G028082P08AtanDown ^ 2) 1 5 = q11EdgeS005G028082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G028082P08AtanDown = N3.frac (4240872269) (549755813888) := by simp only [q11EdgeS005G028082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4240872269 : Int) * (4240872269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17984997601973208361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P08AtanDown ^ 2) = (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) := pow_two q11EdgeS005G028082P08AtanDown
  have hBridge8 : (q11EdgeS005G028082P08AtanDown ^ 2) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P08AtanDown ^ 2)) = N3.frac (-17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P08AtanH1 = N3.frac (9636628691830705581528619013435705655762211933161469822969308439214241612492920194723186542694043) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3e269cf85b850619
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P08AtanH2 = N3.frac (19130827715551386442450702412098905235827478646112523394366849184634762717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e5970fc51df00607
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17984997601973208361 : Int) * (19130827715551386442450702412098905235827478646112523394366849184634762717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-344067890587954277045324946453298792958861064834666440195689827413790931454161825724435476837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH2) = N3.frac (-344067890587954277045324946453298792958861064834666440195689827413790931454161825724435476837) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-344067890587954277045324946453298792958861064834666440195689827413790931454161825724435476837 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636628691830705581528619013435705655762211933161469822969308439214241612492920194723186542694043 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH2)) = N3.frac (9636628691830705581528619013435705655762211933161469822969308439214241612492920194723186542694043) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636628691830705581528619013435705655762211933161469822969308439214241612492920194723186542694043 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636628691830705581528619013435705655762211933161469822969308439214241612492920194723186542694043 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH2)) = q11EdgeS005G028082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P08AtanDown ^ 2) 1 4 q11EdgeS005G028082P08AtanH2 q11EdgeS005G028082P08AtanH1 q11EdgeS005G028082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7f858da5672c3d3c : q11EdgeS005G028082P08AtanH0 = N3.frac (8737615579368526028659203260949909840242311695904892967704620601702960599936676274485688551488462654304621919761327022637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P08AtanH0_exact : hsum (-q11EdgeS005G028082P08AtanDown ^ 2) 0 6 = q11EdgeS005G028082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G028082P08AtanDown = N3.frac (4240872269) (549755813888) := by simp only [q11EdgeS005G028082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4240872269 : Int) * (4240872269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17984997601973208361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P08AtanDown ^ 2) = (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) := pow_two q11EdgeS005G028082P08AtanDown
  have hBridge8 : (q11EdgeS005G028082P08AtanDown ^ 2) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P08AtanDown ^ 2)) = N3.frac (-17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P08AtanH0 = N3.frac (8737615579368526028659203260949909840242311695904892967704620601702960599936676274485688551488462654304621919761327022637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7f858da5672c3d3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P08AtanH1 = N3.frac (9636628691830705581528619013435705655762211933161469822969308439214241612492920194723186542694043) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3e269cf85b850619
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17984997601973208361 : Int) * (9636628691830705581528619013435705655762211933161469822969308439214241612492920194723186542694043 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-173314743913681455796671657937957172171284713524485379592943622570660110545150701539133194816238200655903369112493523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH1) = N3.frac (-173314743913681455796671657937957172171284713524485379592943622570660110545150701539133194816238200655903369112493523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-173314743913681455796671657937957172171284713524485379592943622570660110545150701539133194816238200655903369112493523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737615579368526028659203260949909840242311695904892967704620601702960599936676274485688551488462654304621919761327022637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH1)) = N3.frac (8737615579368526028659203260949909840242311695904892967704620601702960599936676274485688551488462654304621919761327022637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737615579368526028659203260949909840242311695904892967704620601702960599936676274485688551488462654304621919761327022637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737615579368526028659203260949909840242311695904892967704620601702960599936676274485688551488462654304621919761327022637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P08AtanDown ^ 2)) * q11EdgeS005G028082P08AtanH1)) = q11EdgeS005G028082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P08AtanDown ^ 2) 0 5 q11EdgeS005G028082P08AtanH1 q11EdgeS005G028082P08AtanH0 q11EdgeS005G028082P08AtanH1_exact hBridge33
theorem q11EdgeS005G028082P08AtanP0_exact : (q11EdgeS005G028082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G028082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_15f0fd56d2797199 : q11EdgeS005G028082P08AtanP1 = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P08AtanP1_exact : (q11EdgeS005G028082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G028082P08AtanP1 = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_15f0fd56d2797199
  have hBridge2 : q11EdgeS005G028082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P08AtanDown = N3.frac (4240872269) (549755813888) := by simp only [q11EdgeS005G028082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4240872269 : Int) * (4240872269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17984997601973208361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P08AtanDown ^ 2) = (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) := pow_two q11EdgeS005G028082P08AtanDown
  have hBridge10 : (q11EdgeS005G028082P08AtanDown ^ 2) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17984997601973208361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17984997601973208361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P08AtanP0 * (q11EdgeS005G028082P08AtanDown ^ 2)) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17984997601973208361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (17984997601973208361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P08AtanP0 * (q11EdgeS005G028082P08AtanDown ^ 2)) = q11EdgeS005G028082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P08AtanDown ^ 2) 0 q11EdgeS005G028082P08AtanP0 q11EdgeS005G028082P08AtanP1 q11EdgeS005G028082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_498170ed6d7ca51c : q11EdgeS005G028082P08AtanP2 = N3.frac (323460138742982055277663418435920306321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P08AtanP2_exact : (q11EdgeS005G028082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G028082P08AtanP2 = N3.frac (323460138742982055277663418435920306321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_498170ed6d7ca51c
  have hBridge2 : q11EdgeS005G028082P08AtanP1 = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_15f0fd56d2797199
  have hBridge3 : q11EdgeS005G028082P08AtanDown = N3.frac (4240872269) (549755813888) := by simp only [q11EdgeS005G028082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4240872269 : Int) * (4240872269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17984997601973208361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P08AtanDown ^ 2) = (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) := pow_two q11EdgeS005G028082P08AtanDown
  have hBridge10 : (q11EdgeS005G028082P08AtanDown ^ 2) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17984997601973208361 : Int) * (17984997601973208361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (323460138742982055277663418435920306321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P08AtanP1 * (q11EdgeS005G028082P08AtanDown ^ 2)) = N3.frac (323460138742982055277663418435920306321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (323460138742982055277663418435920306321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (323460138742982055277663418435920306321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P08AtanP1 * (q11EdgeS005G028082P08AtanDown ^ 2)) = q11EdgeS005G028082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P08AtanDown ^ 2) 1 q11EdgeS005G028082P08AtanP1 q11EdgeS005G028082P08AtanP2 q11EdgeS005G028082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_036e7a16c83210dc : q11EdgeS005G028082P08AtanP3 = N3.frac (5817429819626453531229716135724672096776049320762278349881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P08AtanP3_exact : (q11EdgeS005G028082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G028082P08AtanP3 = N3.frac (5817429819626453531229716135724672096776049320762278349881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_036e7a16c83210dc
  have hBridge2 : q11EdgeS005G028082P08AtanP2 = N3.frac (323460138742982055277663418435920306321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_498170ed6d7ca51c
  have hBridge3 : q11EdgeS005G028082P08AtanDown = N3.frac (4240872269) (549755813888) := by simp only [q11EdgeS005G028082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4240872269 : Int) * (4240872269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17984997601973208361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P08AtanDown ^ 2) = (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) := pow_two q11EdgeS005G028082P08AtanDown
  have hBridge10 : (q11EdgeS005G028082P08AtanDown ^ 2) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (323460138742982055277663418435920306321 : Int) * (17984997601973208361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5817429819626453531229716135724672096776049320762278349881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P08AtanP2 * (q11EdgeS005G028082P08AtanDown ^ 2)) = N3.frac (5817429819626453531229716135724672096776049320762278349881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5817429819626453531229716135724672096776049320762278349881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5817429819626453531229716135724672096776049320762278349881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P08AtanP2 * (q11EdgeS005G028082P08AtanDown ^ 2)) = q11EdgeS005G028082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P08AtanDown ^ 2) 2 q11EdgeS005G028082P08AtanP2 q11EdgeS005G028082P08AtanP3 q11EdgeS005G028082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d1ccccff4f1e973e : q11EdgeS005G028082P08AtanP4 = N3.frac (104626461355629200815295609754289952411972748546733107957418243818994472555041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P08AtanP4_exact : (q11EdgeS005G028082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G028082P08AtanP4 = N3.frac (104626461355629200815295609754289952411972748546733107957418243818994472555041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d1ccccff4f1e973e
  have hBridge2 : q11EdgeS005G028082P08AtanP3 = N3.frac (5817429819626453531229716135724672096776049320762278349881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_036e7a16c83210dc
  have hBridge3 : q11EdgeS005G028082P08AtanDown = N3.frac (4240872269) (549755813888) := by simp only [q11EdgeS005G028082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4240872269 : Int) * (4240872269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17984997601973208361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P08AtanDown ^ 2) = (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) := pow_two q11EdgeS005G028082P08AtanDown
  have hBridge10 : (q11EdgeS005G028082P08AtanDown ^ 2) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5817429819626453531229716135724672096776049320762278349881 : Int) * (17984997601973208361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (104626461355629200815295609754289952411972748546733107957418243818994472555041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P08AtanP3 * (q11EdgeS005G028082P08AtanDown ^ 2)) = N3.frac (104626461355629200815295609754289952411972748546733107957418243818994472555041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104626461355629200815295609754289952411972748546733107957418243818994472555041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (104626461355629200815295609754289952411972748546733107957418243818994472555041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P08AtanP3 * (q11EdgeS005G028082P08AtanDown ^ 2)) = q11EdgeS005G028082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P08AtanDown ^ 2) 3 q11EdgeS005G028082P08AtanP3 q11EdgeS005G028082P08AtanP4 q11EdgeS005G028082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e68a6a19099d04f1 : q11EdgeS005G028082P08AtanP5 = N3.frac (1881706656583933731481780518185930697687202183595995178391272385137923733993254716759991933897801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P08AtanP5_exact : (q11EdgeS005G028082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G028082P08AtanP5 = N3.frac (1881706656583933731481780518185930697687202183595995178391272385137923733993254716759991933897801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e68a6a19099d04f1
  have hBridge2 : q11EdgeS005G028082P08AtanP4 = N3.frac (104626461355629200815295609754289952411972748546733107957418243818994472555041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d1ccccff4f1e973e
  have hBridge3 : q11EdgeS005G028082P08AtanDown = N3.frac (4240872269) (549755813888) := by simp only [q11EdgeS005G028082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4240872269 : Int) * (4240872269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17984997601973208361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P08AtanDown ^ 2) = (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) := pow_two q11EdgeS005G028082P08AtanDown
  have hBridge10 : (q11EdgeS005G028082P08AtanDown ^ 2) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104626461355629200815295609754289952411972748546733107957418243818994472555041 : Int) * (17984997601973208361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1881706656583933731481780518185930697687202183595995178391272385137923733993254716759991933897801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P08AtanP4 * (q11EdgeS005G028082P08AtanDown ^ 2)) = N3.frac (1881706656583933731481780518185930697687202183595995178391272385137923733993254716759991933897801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1881706656583933731481780518185930697687202183595995178391272385137923733993254716759991933897801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1881706656583933731481780518185930697687202183595995178391272385137923733993254716759991933897801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P08AtanP4 * (q11EdgeS005G028082P08AtanDown ^ 2)) = q11EdgeS005G028082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P08AtanDown ^ 2) 4 q11EdgeS005G028082P08AtanP4 q11EdgeS005G028082P08AtanP5 q11EdgeS005G028082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6a9b1570d6376516 : q11EdgeS005G028082P08AtanP6 = N3.frac (33842489706279071666979640800530498189322047827931683364347680439769179224634287747212964831884812544537300252714161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P08AtanP6_exact : (q11EdgeS005G028082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G028082P08AtanP6 = N3.frac (33842489706279071666979640800530498189322047827931683364347680439769179224634287747212964831884812544537300252714161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6a9b1570d6376516
  have hBridge2 : q11EdgeS005G028082P08AtanP5 = N3.frac (1881706656583933731481780518185930697687202183595995178391272385137923733993254716759991933897801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e68a6a19099d04f1
  have hBridge3 : q11EdgeS005G028082P08AtanDown = N3.frac (4240872269) (549755813888) := by simp only [q11EdgeS005G028082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4240872269 : Int) * (4240872269 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (17984997601973208361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P08AtanDown ^ 2) = (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanDown) := pow_two q11EdgeS005G028082P08AtanDown
  have hBridge10 : (q11EdgeS005G028082P08AtanDown ^ 2) = N3.frac (17984997601973208361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1881706656583933731481780518185930697687202183595995178391272385137923733993254716759991933897801 : Int) * (17984997601973208361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (33842489706279071666979640800530498189322047827931683364347680439769179224634287747212964831884812544537300252714161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P08AtanP5 * (q11EdgeS005G028082P08AtanDown ^ 2)) = N3.frac (33842489706279071666979640800530498189322047827931683364347680439769179224634287747212964831884812544537300252714161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33842489706279071666979640800530498189322047827931683364347680439769179224634287747212964831884812544537300252714161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (33842489706279071666979640800530498189322047827931683364347680439769179224634287747212964831884812544537300252714161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P08AtanP5 * (q11EdgeS005G028082P08AtanDown ^ 2)) = q11EdgeS005G028082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P08AtanDown ^ 2) 5 q11EdgeS005G028082P08AtanP5 q11EdgeS005G028082P08AtanP6 q11EdgeS005G028082P08AtanP5_exact hBridge19
def q11EdgeS005G028082P08AtanSeries : QI := ⟨((145589863806666947695307975480998297823595613619774523639166794448962742986024015864316935750764186021588350653057282442343889282694618690661245233835440731 : Rat) / (45045 * 2 ^ 507)), ((145589863823832372921014015301602542462060248992431336496442002720729579671000948290714055965382696282920328635934538660032380001892261029600814672405693861 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G028082P08AtanShifted : QI := ⟨((848415589468181192813719589425797196127280145202967923982221700738344447929518431947197741398902158686295328925225222575215113749893135712181366641844022137483097157631339 : Rat) / (4295825958251953125 * 2 ^ 507)), ((169683117893963643066462859086407369820604342257738312712115876294121985936107927464286027402182178994928433410289304566213806501029060551058284015771000497096746832710993 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G028082P08AtanPositive : QI := ⟨((395780089587982082762955320304837709694274388551146613017566309415658706304729515226353766242834602047226762536923905746535930204530805059466710417300653412656302965437103 : Rat) / (859165191650390625 * 2 ^ 507)), ((1978900447941547436342370933991163169131118887863282827945705746424085005306057627921766018504590472435413078869240508722350811641097473065456434583640554023225949655696021 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G028082P08AtanValue : QI := ⟨((-604420656295 : Rat) / 549755813888), ((-302210328147 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6fd4d89b8bf97f43 : q11EdgeS005G028082P08AtanSeries.lo = N3.frac (145589863806666947695307975480998297823595613619774523639166794448962742986024015864316935750764186021588350653057282442343889282694618690661245233835440731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1996055a0be6da9d : q11EdgeS005G028082P08AtanSeries.hi = N3.frac (145589863823832372921014015301602542462060248992431336496442002720729579671000948290714055965382696282920328635934538660032380001892261029600814672405693861) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P08AtanSeries_exact : atser q11EdgeS005G028082P08AtanRatio = q11EdgeS005G028082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G028082P08AtanRatio q11EdgeS005G028082P08AtanDown q11EdgeS005G028082P08AtanUp q11EdgeS005G028082P08AtanH0 q11EdgeS005G028082P08AtanP6 q11EdgeS005G028082P08AtanSeries
    q11EdgeS005G028082P08AtanDown_exact q11EdgeS005G028082P08AtanUp_exact q11EdgeS005G028082P08AtanH0_exact q11EdgeS005G028082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P08AtanDown = N3.frac (4240872269) (549755813888) := by simp only [q11EdgeS005G028082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P08AtanUp = N3.frac (8481744539) (1099511627776) := by simp only [q11EdgeS005G028082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P08AtanH0 = N3.frac (8737615579368526028659203260949909840242311695904892967704620601702960599936676274485688551488462654304621919761327022637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7f858da5672c3d3c
  have hBridge7 : q11EdgeS005G028082P08AtanP6 = N3.frac (33842489706279071666979640800530498189322047827931683364347680439769179224634287747212964831884812544537300252714161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6a9b1570d6376516
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (4240872269 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G028082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4240872269 : Int) * (8737615579368526028659203260949909840242311695904892967704620601702960599936676274485688551488462654304621919761327022637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (37055111607726350566345514360996843239533839911617421448151638092928179783471053568496588815378199944082604578045354868941588553353 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanH0) = N3.frac (37055111607726350566345514360996843239533839911617421448151638092928179783471053568496588815378199944082604578045354868941588553353) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4240872269 : Int) * (33842489706279071666979640800530498189322047827931683364347680439769179224634287747212964831884812544537300252714161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (143521676109276870207557561658550750259850584543767159606350701251490836934642472573721944592812548522391564077862177368501309 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanP6) = N3.frac (143521676109276870207557561658550750259850584543767159606350701251490836934642472573721944592812548522391564077862177368501309) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (143521676109276870207557561658550750259850584543767159606350701251490836934642472573721944592812548522391564077862177368501309 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (143521676109276870207557561658550750259850584543767159606350701251490836934642472573721944592812548522391564077862177368501309 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanP6) / (13 : Rat)) = N3.frac (143521676109276870207557561658550750259850584543767159606350701251490836934642472573721944592812548522391564077862177368501309) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((37055111607726350566345514360996843239533839911617421448151638092928179783471053568496588815378199944082604578045354868941588553353 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (143521676109276870207557561658550750259850584543767159606350701251490836934642472573721944592812548522391564077862177368501309 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (145589863806666947695307975480998297823595613619774523639166794448962742986024015864316935750764186021588350653057282442343889282694618690661245233835440731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanH0) - ((q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanP6) / (13 : Rat))) = N3.frac (145589863806666947695307975480998297823595613619774523639166794448962742986024015864316935750764186021588350653057282442343889282694618690661245233835440731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((37055111607726350566345514360996843239533839911617421448151638092928179783471053568496588815378199944082604578045354868941588553353 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (143521676109276870207557561658550750259850584543767159606350701251490836934642472573721944592812548522391564077862177368501309 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (145589863806666947695307976475603513260884324158148425932923493749727293874330431936327295423595685978660685588950358470534850542868157750246134397549512101 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanH0) + ((q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanP6) / (13 : Rat))) = N3.frac (145589863806666947695307976475603513260884324158148425932923493749727293874330431936327295423595685978660685588950358470534850542868157750246134397549512101) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((8481744539 : Int) * 549755813888 - (4240872269 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G028082P08AtanUp - q11EdgeS005G028082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((145589863806666947695307976475603513260884324158148425932923493749727293874330431936327295423595685978660685588950358470534850542868157750246134397549512101 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (145589863823832372921014015301602542462060248992431336496442002720729579671000948290714055965382696282920328635934538660032380001892261029600814672405693861 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanH0) + ((q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P08AtanUp - q11EdgeS005G028082P08AtanDown)) = N3.frac (145589863823832372921014015301602542462060248992431336496442002720729579671000948290714055965382696282920328635934538660032380001892261029600814672405693861) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G028082P08AtanSeries.lo = N3.frac (145589863806666947695307975480998297823595613619774523639166794448962742986024015864316935750764186021588350653057282442343889282694618690661245233835440731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6fd4d89b8bf97f43
  have hBridge52 : q11EdgeS005G028082P08AtanSeries.hi = N3.frac (145589863823832372921014015301602542462060248992431336496442002720729579671000948290714055965382696282920328635934538660032380001892261029600814672405693861) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1996055a0be6da9d
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (145589863806666947695307975480998297823595613619774523639166794448962742986024015864316935750764186021588350653057282442343889282694618690661245233835440731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (145589863806666947695307975480998297823595613619774523639166794448962742986024015864316935750764186021588350653057282442343889282694618690661245233835440731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanH0) - ((q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanP6) / (13 : Rat))) = q11EdgeS005G028082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (145589863823832372921014015301602542462060248992431336496442002720729579671000948290714055965382696282920328635934538660032380001892261029600814672405693861 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (145589863823832372921014015301602542462060248992431336496442002720729579671000948290714055965382696282920328635934538660032380001892261029600814672405693861 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanH0) + ((q11EdgeS005G028082P08AtanDown * q11EdgeS005G028082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P08AtanUp - q11EdgeS005G028082P08AtanDown)) = q11EdgeS005G028082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c6fc5629feb941b4 : q11EdgeS005G028082P08AtanShifted.lo = N3.frac (848415589468181192813719589425797196127280145202967923982221700738344447929518431947197741398902158686295328925225222575215113749893135712181366641844022137483097157631339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98d6510e6c743643 : q11EdgeS005G028082P08AtanShifted.hi = N3.frac (169683117893963643066462859086407369820604342257738312712115876294121985936107927464286027402182178994928433410289304566213806501029060551058284015771000497096746832710993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P08AtanShifted_exact : atanS q11EdgeS005G028082P08AtanReduced = q11EdgeS005G028082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G028082P08AtanReduced q11EdgeS005G028082P08AtanRatio q11EdgeS005G028082P08AtanIndex q11EdgeS005G028082P08AtanSeries q11EdgeS005G028082P08AtanShifted
    q11EdgeS005G028082P08AtanIndex_exact q11EdgeS005G028082P08AtanRatio_exact q11EdgeS005G028082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P08AtanSeries.lo = N3.frac (145589863806666947695307975480998297823595613619774523639166794448962742986024015864316935750764186021588350653057282442343889282694618690661245233835440731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6fd4d89b8bf97f43
  have hBridge9 : q11EdgeS005G028082P08AtanSeries.hi = N3.frac (145589863823832372921014015301602542462060248992431336496442002720729579671000948290714055965382696282920328635934538660032380001892261029600814672405693861) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1996055a0be6da9d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (145589863806666947695307975480998297823595613619774523639166794448962742986024015864316935750764186021588350653057282442343889282694618690661245233835440731 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (848415589468181192813719589425797196127280145202967923982221700738344447929518431947197741398902158686295328925225222575215113749893135712181366641844022137483097157631339 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G028082P08AtanSeries.lo) = N3.frac (848415589468181192813719589425797196127280145202967923982221700738344447929518431947197741398902158686295328925225222575215113749893135712181366641844022137483097157631339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (145589863823832372921014015301602542462060248992431336496442002720729579671000948290714055965382696282920328635934538660032380001892261029600814672405693861 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (169683117893963643066462859086407369820604342257738312712115876294121985936107927464286027402182178994928433410289304566213806501029060551058284015771000497096746832710993 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G028082P08AtanSeries.hi) = N3.frac (169683117893963643066462859086407369820604342257738312712115876294121985936107927464286027402182178994928433410289304566213806501029060551058284015771000497096746832710993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G028082P08AtanShifted.lo = N3.frac (848415589468181192813719589425797196127280145202967923982221700738344447929518431947197741398902158686295328925225222575215113749893135712181366641844022137483097157631339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6fc5629feb941b4
  have hBridge21 : q11EdgeS005G028082P08AtanShifted.hi = N3.frac (169683117893963643066462859086407369820604342257738312712115876294121985936107927464286027402182178994928433410289304566213806501029060551058284015771000497096746832710993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98d6510e6c743643
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (848415589468181192813719589425797196127280145202967923982221700738344447929518431947197741398902158686295328925225222575215113749893135712181366641844022137483097157631339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (848415589468181192813719589425797196127280145202967923982221700738344447929518431947197741398902158686295328925225222575215113749893135712181366641844022137483097157631339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G028082P08AtanSeries.lo) = q11EdgeS005G028082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (169683117893963643066462859086407369820604342257738312712115876294121985936107927464286027402182178994928433410289304566213806501029060551058284015771000497096746832710993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (169683117893963643066462859086407369820604342257738312712115876294121985936107927464286027402182178994928433410289304566213806501029060551058284015771000497096746832710993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G028082P08AtanSeries.hi) = q11EdgeS005G028082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G028082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bed8b195f2aecfe4 : q11EdgeS005G028082P08AtanPositive.lo = N3.frac (395780089587982082762955320304837709694274388551146613017566309415658706304729515226353766242834602047226762536923905746535930204530805059466710417300653412656302965437103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_038aa8a1639e9830 : q11EdgeS005G028082P08AtanPositive.hi = N3.frac (1978900447941547436342370933991163169131118887863282827945705746424085005306057627921766018504590472435413078869240508722350811641097473065456434583640554023225949655696021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G028082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P08AtanPositive_exact : atanP q11EdgeS005G028082P08AtanMagnitude = q11EdgeS005G028082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082P08AtanMagnitude q11EdgeS005G028082P08AtanReduced q11EdgeS005G028082P08AtanShifted q11EdgeS005G028082P08AtanPositive
    q11EdgeS005G028082P08AtanReduced_exact q11EdgeS005G028082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P08AtanMagnitude = N3.frac (2766686458801632383023) (1410124652675000000000) := by simp only [q11EdgeS005G028082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1410124652675000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1410124652675000000000 < (2766686458801632383023 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G028082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G028082P08AtanShifted.lo = N3.frac (848415589468181192813719589425797196127280145202967923982221700738344447929518431947197741398902158686295328925225222575215113749893135712181366641844022137483097157631339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6fc5629feb941b4
  have hBridge24 : q11EdgeS005G028082P08AtanShifted.hi = N3.frac (169683117893963643066462859086407369820604342257738312712115876294121985936107927464286027402182178994928433410289304566213806501029060551058284015771000497096746832710993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_98d6510e6c743643
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (169683117893963643066462859086407369820604342257738312712115876294121985936107927464286027402182178994928433410289304566213806501029060551058284015771000497096746832710993 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (395780089587982082762955320304837709694274388551146613017566309415658706304729515226353766242834602047226762536923905746535930204530805059466710417300653412656302965437103 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082P08AtanShifted.hi) = N3.frac (395780089587982082762955320304837709694274388551146613017566309415658706304729515226353766242834602047226762536923905746535930204530805059466710417300653412656302965437103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (848415589468181192813719589425797196127280145202967923982221700738344447929518431947197741398902158686295328925225222575215113749893135712181366641844022137483097157631339 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1978900447941547436342370933991163169131118887863282827945705746424085005306057627921766018504590472435413078869240508722350811641097473065456434583640554023225949655696021 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082P08AtanShifted.lo) = N3.frac (1978900447941547436342370933991163169131118887863282827945705746424085005306057627921766018504590472435413078869240508722350811641097473065456434583640554023225949655696021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G028082P08AtanPositive.lo = N3.frac (395780089587982082762955320304837709694274388551146613017566309415658706304729515226353766242834602047226762536923905746535930204530805059466710417300653412656302965437103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bed8b195f2aecfe4
  have hBridge46 : q11EdgeS005G028082P08AtanPositive.hi = N3.frac (1978900447941547436342370933991163169131118887863282827945705746424085005306057627921766018504590472435413078869240508722350811641097473065456434583640554023225949655696021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_038aa8a1639e9830
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (395780089587982082762955320304837709694274388551146613017566309415658706304729515226353766242834602047226762536923905746535930204530805059466710417300653412656302965437103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (395780089587982082762955320304837709694274388551146613017566309415658706304729515226353766242834602047226762536923905746535930204530805059466710417300653412656302965437103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082P08AtanShifted.hi) = q11EdgeS005G028082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1978900447941547436342370933991163169131118887863282827945705746424085005306057627921766018504590472435413078869240508722350811641097473065456434583640554023225949655696021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1978900447941547436342370933991163169131118887863282827945705746424085005306057627921766018504590472435413078869240508722350811641097473065456434583640554023225949655696021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082P08AtanShifted.lo) = q11EdgeS005G028082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G028082P08AtanValue_exact : atanI q11EdgeS005G028082P08AtanArgument = q11EdgeS005G028082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G028082P08AtanArgument q11EdgeS005G028082P08AtanMagnitude q11EdgeS005G028082P08AtanPositive q11EdgeS005G028082P08AtanValue
    q11EdgeS005G028082P08AtanMagnitude_exact q11EdgeS005G028082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P08AtanArgument = N3.frac (-2766686458801632383023) (1410124652675000000000) := by simp only [q11EdgeS005G028082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1410124652675000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-2766686458801632383023 : Int) * 1 < (0 : Int) * 1410124652675000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G028082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P08AtanPositive.lo = N3.frac (395780089587982082762955320304837709694274388551146613017566309415658706304729515226353766242834602047226762536923905746535930204530805059466710417300653412656302965437103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bed8b195f2aecfe4
  have hBridge10 : q11EdgeS005G028082P08AtanPositive.hi = N3.frac (1978900447941547436342370933991163169131118887863282827945705746424085005306057627921766018504590472435413078869240508722350811641097473065456434583640554023225949655696021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_038aa8a1639e9830
  have hBridge11 : (-q11EdgeS005G028082P08AtanPositive.hi) = N3.frac (-1978900447941547436342370933991163169131118887863282827945705746424085005306057627921766018504590472435413078869240508722350811641097473065456434583640554023225949655696021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1978900447941547436342370933991163169131118887863282827945705746424085005306057627921766018504590472435413078869240508722350811641097473065456434583640554023225949655696021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1208841312590 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-1978900447941547436342370933991163169131118887863282827945705746424085005306057627921766018504590472435413078869240508722350811641097473065456434583640554023225949655696021 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44516015738939801134960301405440301648514363543248983942732851645658986697649995737997176929399640250498371384758185658250684906945247629707328400210383422241200043720704 rfl
  have hInt14 : (-1978900447941547436342370933991163169131118887863282827945705746424085005306057627921766018504590472435413078869240508722350811641097473065456434583640554023225949655696021 : Int) * 1099511627776 < ((-1208841312590 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1755409276408053735666115502959784354254789359161949422335036431507299348984095186448488434750536306512950001253497959344315127118316074759052236117165616577758799956279295 rfl
  have hBridge15 : (rdn (-q11EdgeS005G028082P08AtanPositive.hi)) = N3.frac (-1208841312590) 1099511627776 := root129_rdn_cert (-1208841312590 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G028082P08AtanPositive.lo) = N3.frac (-395780089587982082762955320304837709694274388551146613017566309415658706304729515226353766242834602047226762536923905746535930204530805059466710417300653412656302965437103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (395780089587982082762955320304837709694274388551146613017566309415658706304729515226353766242834602047226762536923905746535930204530805059466710417300653412656302965437103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1208841312588 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (-395780089587982082762955320304837709694274388551146613017566309415658706304729515226353766242834602047226762536923905746535930204530805059466710417300653412656302965437103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8903205522634526497855084143739660238113957524419447877772240410480866188034945139990854910791710029291328958032703840717395162421732732309161871151686446035013124227071 rfl
  have hInt19 : (-395780089587982082762955320304837709694274388551146613017566309415658706304729515226353766242834602047226762536923905746535930204530805059466710417300653412656302965437103 : Int) * 1099511627776 ≤ (-1208841312588 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 351081852906764180862360076729305270942546787016620233377781616220110800948314091297306267425195479323398345569618525159795767242630531745442751032323513553964986875772928 rfl
  have hBridge20 : (rup (-q11EdgeS005G028082P08AtanPositive.lo)) = N3.frac (-1208841312588) 1099511627776 := root129_rup_cert (-1208841312588 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G028082P08AtanValue.lo = N3.frac (-604420656295) (549755813888) := by simp only [q11EdgeS005G028082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G028082P08AtanValue.hi = N3.frac (-302210328147) (274877906944) := by simp only [q11EdgeS005G028082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1208841312590 : Int) * 549755813888 = (-604420656295 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G028082P08AtanPositive.hi)) = q11EdgeS005G028082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1208841312588 : Int) * 274877906944 = (-302210328147 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G028082P08AtanPositive.lo)) = q11EdgeS005G028082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G028082P08 : EV := ⟨⟨((46347554595 : Rat) / 274877906944), ((185390218383 : Rat) / 1099511627776)⟩, ⟨((658277537407 : Rat) / 2199023255552), ((658277537409 : Rat) / 2199023255552)⟩, ⟨((-604420656295 : Rat) / 549755813888), ((-302210328147 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G028082P08AtU_exact : edge q11EdgeS005G028082P08U q11EdgeS005G028082Y = q11EdgeS005G028082P08 := by
  refine q11Edge082_exact q11EdgeS005G028082P08U q11EdgeS005G028082Y q11EdgeS005G028082P08LogArgument q11EdgeS005G028082P08AtanArgument q11EdgeS005G028082P08LogValue q11EdgeS005G028082P08AtanValue q11EdgeS005G028082P08
    q11EdgeS005G028082P08LogArgument_exact q11EdgeS005G028082P08AtanArgument_exact q11EdgeS005G028082P08LogValue_exact q11EdgeS005G028082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P08U = N3.frac (-19366805211611426681161) (16113808892737770805000) := by simp only [q11EdgeS005G028082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (16113808892737770805000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-19366805211611426681161 : Int) * 1 < (0 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge19 : q11EdgeS005G028082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3222761778547554161 ≤ (1974174513745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G028082P08LogValue.lo = N3.frac (658277537407) (1099511627776) := by simp only [q11EdgeS005G028082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G028082P08LogValue.hi = N3.frac (658277537409) (1099511627776) := by simp only [q11EdgeS005G028082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (658277537407 : Int) * (2199023255552 : Int) = (658277537407 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P08LogValue.lo) = N3.frac (658277537407) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (658277537409 : Int) * (2199023255552 : Int) = (658277537409 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P08LogValue.hi) = N3.frac (658277537409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G028082P08AtanValue.lo = N3.frac (-604420656295) (549755813888) := by simp only [q11EdgeS005G028082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G028082P08AtanValue.hi = N3.frac (-302210328147) (274877906944) := by simp only [q11EdgeS005G028082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((658277537409 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1540745718143 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1540745718143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-19366805211611426681161 : Int) * (-1540745718143 : Int) * (35434640490650981125846319759360000 : Int) = (29839322203899842684130196034004023 : Int) * 16113808892737770805000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P08LogValue.hi) - (1 : Rat))) = N3.frac (29839322203899842684130196034004023) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1974174513745000000 : Int) * (-604420656295 : Int) * (27683312883321079004567437312 : Int) = (-18644247738103365598043359375 : Int) * 3222761778547554161 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G028082Y * q11EdgeS005G028082P08AtanValue.lo) = N3.frac (-18644247738103365598043359375) (27683312883321079004567437312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (27683312883321079004567437312 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((29839322203899842684130196034004023 : Int) * 27683312883321079004567437312 + (-18644247738103365598043359375 : Int) * 35434640490650981125846319759360000) * (35434640490650981125846319759360000 : Int) = (5974685099127534718634696034004023 : Int) * 35434640490650981125846319759360000 * 27683312883321079004567437312 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P08AtanValue.lo)) = N3.frac (5974685099127534718634696034004023) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((658277537407 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1540745718145 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1540745718145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7086928098130196225169263951872000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-19366805211611426681161 : Int) * (-1540745718145 : Int) * (7086928098130196225169263951872000 : Int) = (5967864440787715258910683777473269 : Int) * 16113808892737770805000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P08LogValue.lo) - (1 : Rat))) = N3.frac (5967864440787715258910683777473269) (7086928098130196225169263951872000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (13841656441660539502283718656 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1974174513745000000 : Int) * (-302210328147 : Int) * (13841656441660539502283718656 : Int) = (-9322123869036259560633046875 : Int) * 3222761778547554161 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G028082Y * q11EdgeS005G028082P08AtanValue.hi) = N3.frac (-9322123869036259560633046875) (13841656441660539502283718656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7086928098130196225169263951872000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (13841656441660539502283718656 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (7086928098130196225169263951872000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((5967864440787715258910683777473269 : Int) * 13841656441660539502283718656 + (-9322123869036259560633046875 : Int) * 7086928098130196225169263951872000) * (7086928098130196225169263951872000 : Int) = (1194937019841150363866563777473269 : Int) * 7086928098130196225169263951872000 * 13841656441660539502283718656 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P08AtanValue.hi)) = N3.frac (1194937019841150363866563777473269) (7086928098130196225169263951872000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (35434640490650981125846319759360000 : Nat) := by decide +kernel
  have hInt79 : (185390218380 : Int) * 35434640490650981125846319759360000 ≤ (5974685099127534718634696034004023 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5974685099127534718634696034004023 : Int) * 1099511627776 < ((185390218380 : Int)+1) * 35434640490650981125846319759360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P08AtanValue.lo))) = N3.frac (185390218380) 1099511627776 := root129_rdn_cert (185390218380 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7086928098130196225169263951872000 : Nat) := by decide +kernel
  have hInt83 : ((185390218383 : Int)-1) * 7086928098130196225169263951872000 < (1194937019841150363866563777473269 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1194937019841150363866563777473269 : Int) * 1099511627776 ≤ (185390218383 : Int) * 7086928098130196225169263951872000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P08AtanValue.hi))) = N3.frac (185390218383) 1099511627776 := root129_rup_cert (185390218383 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G028082P08.g.lo = N3.frac (46347554595) (274877906944) := by simp only [q11EdgeS005G028082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (185390218380 : Int) * 274877906944 = (46347554595 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P08AtanValue.lo))) = q11EdgeS005G028082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G028082P08.g.hi = N3.frac (185390218383) (1099511627776) := by simp only [q11EdgeS005G028082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (185390218383 : Int) * 1099511627776 = (185390218383 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P08AtanValue.hi))) = q11EdgeS005G028082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G028082P08.l.lo = N3.frac (658277537407) (2199023255552) := by simp only [q11EdgeS005G028082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (658277537407 : Int) * 2199023255552 = (658277537407 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P08LogValue.lo) = q11EdgeS005G028082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G028082P08.l.hi = N3.frac (658277537409) (2199023255552) := by simp only [q11EdgeS005G028082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (658277537409 : Int) * 2199023255552 = (658277537409 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P08LogValue.hi) = q11EdgeS005G028082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G028082P08.a.lo = N3.frac (-604420656295) (549755813888) := by simp only [q11EdgeS005G028082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-604420656295 : Int) * 549755813888 = (-604420656295 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G028082P08AtanValue.lo = q11EdgeS005G028082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G028082P08.a.hi = N3.frac (-302210328147) (274877906944) := by simp only [q11EdgeS005G028082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-302210328147 : Int) * 274877906944 = (-302210328147 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G028082P08AtanValue.hi = q11EdgeS005G028082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G028082P08_exact : edge (q11EdgeS005G028082X - pinnedEdge 8) q11EdgeS005G028082Y = q11EdgeS005G028082P08 := by
  rw [q11EdgeS005G028082P08U_exact]
  exact q11EdgeS005G028082P08AtU_exact

end Li2Lean.P0.Q11Data
end
