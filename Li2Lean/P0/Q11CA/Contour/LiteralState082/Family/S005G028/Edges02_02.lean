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

def q11EdgeS005G028082P02U : Rat := ((-7281448542058098577411 : Rat) / 16113808892737770805000)
def q11EdgeS005G028082P02LogArgument : Rat := ((150453618138647689215692200614221181959462921 : Rat) / 259654837031674863180278301880710348025000000)
def q11EdgeS005G028082P02AtanArgument : Rat := ((-7281448542058098577411 : Rat) / 9870872568725000000000)
theorem q11EdgeS005G028082P02U_exact : q11EdgeS005G028082X - pinnedEdge 2 = q11EdgeS005G028082P02U := by
  have hBridge1 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((775455904310786825089 : Int) * 32 - (16 : Int) * 16113808892737770805000) * (16113808892737770805000 : Int) = (-7281448542058098577411 : Int) * 16113808892737770805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082X - pinnedEdge 2) = N3.frac (-7281448542058098577411) (16113808892737770805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G028082P02U = N3.frac (-7281448542058098577411) (16113808892737770805000) := by simp only [q11EdgeS005G028082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-7281448542058098577411 : Int) * 16113808892737770805000 = (-7281448542058098577411 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G028082X - pinnedEdge 2) = q11EdgeS005G028082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G028082P02LogArgument_exact : q11EdgeS005G028082P02U ^ 2 + q11EdgeS005G028082Y ^ 2 = q11EdgeS005G028082P02LogArgument := by
  have hBridge1 : q11EdgeS005G028082P02U = N3.frac (-7281448542058098577411) (16113808892737770805000) := by simp only [q11EdgeS005G028082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-7281448542058098577411 : Int) * (-7281448542058098577411 : Int) * (259654837031674863180278301880710348025000000 : Int) = (53019492870640009367566575614221181959462921 : Int) * 16113808892737770805000 * 16113808892737770805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P02U * q11EdgeS005G028082P02U) = N3.frac (53019492870640009367566575614221181959462921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P02U ^ 2) = (q11EdgeS005G028082P02U * q11EdgeS005G028082P02U) := pow_two q11EdgeS005G028082P02U
  have hBridge8 : (q11EdgeS005G028082P02U ^ 2) = N3.frac (53019492870640009367566575614221181959462921) (259654837031674863180278301880710348025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((53019492870640009367566575614221181959462921 : Int) * 10386193481266994527211132075228413921 + (3897365010720307193925025000000000000 : Int) * 259654837031674863180278301880710348025000000) * (259654837031674863180278301880710348025000000 : Int) = (150453618138647689215692200614221181959462921 : Int) * 259654837031674863180278301880710348025000000 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G028082P02U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = N3.frac (150453618138647689215692200614221181959462921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082P02LogArgument = N3.frac (150453618138647689215692200614221181959462921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (150453618138647689215692200614221181959462921 : Int) * 259654837031674863180278301880710348025000000 = (150453618138647689215692200614221181959462921 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G028082P02U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = q11EdgeS005G028082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G028082P02AtanArgument_exact : q11EdgeS005G028082P02U / q11EdgeS005G028082Y = q11EdgeS005G028082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G028082P02U = N3.frac (-7281448542058098577411) (16113808892737770805000) := by simp only [q11EdgeS005G028082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1974174513745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-7281448542058098577411 : Int) * 3222761778547554161 * (9870872568725000000000 : Int) = (-7281448542058098577411 : Int) * 16113808892737770805000 * (1974174513745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P02U / q11EdgeS005G028082Y) = N3.frac (-7281448542058098577411) (9870872568725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G028082P02AtanArgument = N3.frac (-7281448542058098577411) (9870872568725000000000) := by simp only [q11EdgeS005G028082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-7281448542058098577411 : Int) * 9870872568725000000000 = (-7281448542058098577411 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P02U / q11EdgeS005G028082Y) = q11EdgeS005G028082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G028082P02LogK : Int := -1
def q11EdgeS005G028082P02LogDown : Rat := ((1274195424013 : Rat) / 1099511627776)
def q11EdgeS005G028082P02LogUp : Rat := ((637097712007 : Rat) / 549755813888)
def q11EdgeS005G028082P02LogY : Rat := ((174683796237 : Rat) / 2373707051789)
theorem q11EdgeS005G028082P02LogK_exact : logRed q11EdgeS005G028082P02LogArgument = q11EdgeS005G028082P02LogK := by
  have hBridge1 : q11EdgeS005G028082P02LogArgument = N3.frac (150453618138647689215692200614221181959462921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (259654837031674863180278301880710348025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (98497517045377119432671585198977436574135481 : Int) * 150453618138647689215692200614221181959462921 + (-57073105152061265578977687651006107898151786 : Int) * 259654837031674863180278301880710348025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G028082P02LogArgument.num = (150453618138647689215692200614221181959462921 : Int) ∧ q11EdgeS005G028082P02LogArgument.den = (259654837031674863180278301880710348025000000 : Nat) := N3.canonical hInt2 (98497517045377119432671585198977436574135481) (-57073105152061265578977687651006107898151786) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 150453618138647689215692200614221181959462921 := by decide +kernel
  have hInt6 : (150453618138647689215692200614221181959462921 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 150453618138647689215692200614221181959462921 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 259654837031674863180278301880710348025000000 := by decide +kernel
  have hInt9 : (259654837031674863180278301880710348025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 259654837031674863180278301880710348025000000 = 147 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (129827418515837431590139150940355174012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (150453618138647689215692200614221181959462921 : Int) * 2 * (129827418515837431590139150940355174012500000 : Int) = (150453618138647689215692200614221181959462921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G028082P02LogArgument / pow2z (-1 : Int)) = N3.frac (150453618138647689215692200614221181959462921) (129827418515837431590139150940355174012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (129827418515837431590139150940355174012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (150453618138647689215692200614221181959462921 : Int) * 3 ≤ (4 : Int) * 129827418515837431590139150940355174012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G028082P02LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (129827418515837431590139150940355174012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 129827418515837431590139150940355174012500000 ≤ (150453618138647689215692200614221181959462921 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G028082P02LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (146 : Int) - 147 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G028082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G028082P02LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 150453618138647689215692200614221181959462921 : Int) - (Nat.log2 259654837031674863180278301880710348025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G028082P02LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G028082P02LogDown_exact : rdn (q11EdgeS005G028082P02LogArgument / pow2z q11EdgeS005G028082P02LogK) = q11EdgeS005G028082P02LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G028082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G028082P02LogK]
  have hBridge9 : pow2z q11EdgeS005G028082P02LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G028082P02LogArgument = N3.frac (150453618138647689215692200614221181959462921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (129827418515837431590139150940355174012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (150453618138647689215692200614221181959462921 : Int) * 2 * (129827418515837431590139150940355174012500000 : Int) = (150453618138647689215692200614221181959462921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082P02LogArgument / pow2z q11EdgeS005G028082P02LogK) = N3.frac (150453618138647689215692200614221181959462921) (129827418515837431590139150940355174012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (129827418515837431590139150940355174012500000 : Nat) := by decide +kernel
  have hInt18 : (1274195424013 : Int) * 129827418515837431590139150940355174012500000 ≤ (150453618138647689215692200614221181959462921 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (150453618138647689215692200614221181959462921 : Int) * 1099511627776 < ((1274195424013 : Int)+1) * 129827418515837431590139150940355174012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G028082P02LogArgument / pow2z q11EdgeS005G028082P02LogK)) = N3.frac (1274195424013) 1099511627776 := root129_rdn_cert (1274195424013 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G028082P02LogDown = N3.frac (1274195424013) (1099511627776) := by simp only [q11EdgeS005G028082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1274195424013 : Int) * 1099511627776 = (1274195424013 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G028082P02LogArgument / pow2z q11EdgeS005G028082P02LogK)) = q11EdgeS005G028082P02LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G028082P02LogUp_exact : rup (q11EdgeS005G028082P02LogArgument / pow2z q11EdgeS005G028082P02LogK) = q11EdgeS005G028082P02LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G028082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G028082P02LogK]
  have hBridge16 : pow2z q11EdgeS005G028082P02LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G028082P02LogArgument = N3.frac (150453618138647689215692200614221181959462921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (129827418515837431590139150940355174012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (150453618138647689215692200614221181959462921 : Int) * 2 * (129827418515837431590139150940355174012500000 : Int) = (150453618138647689215692200614221181959462921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G028082P02LogArgument / pow2z q11EdgeS005G028082P02LogK) = N3.frac (150453618138647689215692200614221181959462921) (129827418515837431590139150940355174012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (129827418515837431590139150940355174012500000 : Nat) := by decide +kernel
  have hInt25 : ((1274195424014 : Int)-1) * 129827418515837431590139150940355174012500000 < (150453618138647689215692200614221181959462921 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (150453618138647689215692200614221181959462921 : Int) * 1099511627776 ≤ (1274195424014 : Int) * 129827418515837431590139150940355174012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G028082P02LogArgument / pow2z q11EdgeS005G028082P02LogK)) = N3.frac (1274195424014) 1099511627776 := root129_rup_cert (1274195424014 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G028082P02LogUp = N3.frac (637097712007) (549755813888) := by simp only [q11EdgeS005G028082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1274195424014 : Int) * 549755813888 = (637097712007 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G028082P02LogArgument / pow2z q11EdgeS005G028082P02LogK)) = q11EdgeS005G028082P02LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G028082P02LogY_exact : logCoordinate q11EdgeS005G028082P02LogDown = q11EdgeS005G028082P02LogY := by
  have hBridge1 : q11EdgeS005G028082P02LogDown = N3.frac (1274195424013) (1099511627776) := by simp only [q11EdgeS005G028082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1274195424013 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (174683796237 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082P02LogDown - (1 : Rat)) = N3.frac (174683796237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1274195424013 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2373707051789 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P02LogDown + (1 : Rat)) = N3.frac (2373707051789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (174683796237 : Int) * 1099511627776 * (2373707051789 : Int) = (174683796237 : Int) * 1099511627776 * (2373707051789 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G028082P02LogDown - (1 : Rat)) / (q11EdgeS005G028082P02LogDown + (1 : Rat))) = N3.frac (174683796237) (2373707051789) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G028082P02LogDown = ((q11EdgeS005G028082P02LogDown - (1 : Rat)) / (q11EdgeS005G028082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G028082P02LogDown = N3.frac (174683796237) (2373707051789) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G028082P02LogY = N3.frac (174683796237) (2373707051789) := by simp only [q11EdgeS005G028082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (174683796237 : Int) * 2373707051789 = (174683796237 : Int) * 2373707051789 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G028082P02LogDown = q11EdgeS005G028082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G028082P02LogH0 : Rat := ((2190371458704888170085841834547533263450067464325893084811739195208414806020787494969885813573238375291085852223603699899917932 : Rat) / 2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385)
def q11EdgeS005G028082P02LogH1 : Rat := ((389306862581775435676919865102773954599771875225782815474441490352680417158187266120373795331670903489 : Rat) / 1164123199261005708035331810590898030400571605726476650179741644750335937257561012997014002501192035555)
def q11EdgeS005G028082P02LogH2 : Rat := ((13827296535919000016767569095359174583729961500868463348258562270696546437472 : Rat) / 68868948070698441620087033611421045182740696239781834599512253546894322492985)
def q11EdgeS005G028082P02LogH3 : Rat := ((350699155221787427132655219203590118729240748167975 : Rat) / 2444551579098539420830862318159250992327578796300957)
def q11EdgeS005G028082P02LogH4 : Rat := ((62253966702851017227347252 : Rat) / 557814031603569806481951579)
def q11EdgeS005G028082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P02LogP1 : Rat := ((30514428667769735360169 : Rat) / 5634485167712826328100521)
def q11EdgeS005G028082P02LogP2 : Rat := ((931130356920407466370281499654140500151708561 : Rat) / 31747423105175836634167043092977285614643880471441)
def q11EdgeS005G028082P02LogP3 : Rat := ((28412910856642747389778575592698820848329210849624123375342055706809 : Rat) / 178880384599216731480745541847846870604521288934498271687044814407517720761)
def q11EdgeS005G028082P02LogP4 : Rat := ((867003741578725400499986385336508311304359950115688067734501392695153305916656487480690721 : Rat) / 1007898873819052561069551351160950675671490567728551212276832592857433711911308236361051084416616481)
def q11EdgeS005G028082P02LogP5 : Rat := ((26456123827093481635629811486643863449146115069163565420889825070243282527396879369922744165930498818561831291849 : Rat) / 5678991255087913150660834319702553836436412747145008166523433906963245188496580466773042197631131152474601291392154473286601)
def q11EdgeS005G028082P02LogP6 : Rat := ((807293503347527301313823831995085094620083097903227527889400134146867732595090667532590143703990747145000132491142289227310604568962481 : Rat) / 31998191994363694412061993550529740862767438992578371230602347607317938312526507468696180282296909460276698813241096246291077951961059642240370419121)
theorem q11EdgeS005G028082P02LogH6_exact : hsum (q11EdgeS005G028082P02LogY ^ 2) 6 0 = q11EdgeS005G028082P02LogH6 := by
  have hBridge1 : q11EdgeS005G028082P02LogY = N3.frac (174683796237) (2373707051789) := by simp only [q11EdgeS005G028082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (174683796237 : Int) * (174683796237 : Int) * (5634485167712826328100521 : Int) = (30514428667769735360169 : Int) * 2373707051789 * 2373707051789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) = N3.frac (30514428667769735360169) (5634485167712826328100521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P02LogY ^ 2) = (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) := pow_two q11EdgeS005G028082P02LogY
  have hBridge8 : (q11EdgeS005G028082P02LogY ^ 2) = N3.frac (30514428667769735360169) (5634485167712826328100521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G028082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G028082P02LogH5_exact : hsum (q11EdgeS005G028082P02LogY ^ 2) 5 1 = q11EdgeS005G028082P02LogH5 := by
  have hBridge1 : q11EdgeS005G028082P02LogY = N3.frac (174683796237) (2373707051789) := by simp only [q11EdgeS005G028082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (174683796237 : Int) * (174683796237 : Int) * (5634485167712826328100521 : Int) = (30514428667769735360169 : Int) * 2373707051789 * 2373707051789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) = N3.frac (30514428667769735360169) (5634485167712826328100521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P02LogY ^ 2) = (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) := pow_two q11EdgeS005G028082P02LogY
  have hBridge8 : (q11EdgeS005G028082P02LogY ^ 2) = N3.frac (30514428667769735360169) (5634485167712826328100521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30514428667769735360169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5634485167712826328100521 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH6)) = q11EdgeS005G028082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P02LogY ^ 2) 5 0 q11EdgeS005G028082P02LogH6 q11EdgeS005G028082P02LogH5 q11EdgeS005G028082P02LogH6_exact hBridge32
theorem q11EdgeS005G028082P02LogH4_exact : hsum (q11EdgeS005G028082P02LogY ^ 2) 4 2 = q11EdgeS005G028082P02LogH4 := by
  have hBridge1 : q11EdgeS005G028082P02LogY = N3.frac (174683796237) (2373707051789) := by simp only [q11EdgeS005G028082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (174683796237 : Int) * (174683796237 : Int) * (5634485167712826328100521 : Int) = (30514428667769735360169 : Int) * 2373707051789 * 2373707051789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) = N3.frac (30514428667769735360169) (5634485167712826328100521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P02LogY ^ 2) = (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) := pow_two q11EdgeS005G028082P02LogY
  have hBridge8 : (q11EdgeS005G028082P02LogY ^ 2) = N3.frac (30514428667769735360169) (5634485167712826328100521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P02LogH4 = N3.frac (62253966702851017227347252) (557814031603569806481951579) := by simp only [q11EdgeS005G028082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (61979336844841089609105731 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30514428667769735360169 : Int) * (1 : Int) * (61979336844841089609105731 : Int) = (30514428667769735360169 : Int) * 5634485167712826328100521 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH5) = N3.frac (30514428667769735360169) (61979336844841089609105731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61979336844841089609105731 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (557814031603569806481951579 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 61979336844841089609105731 + (30514428667769735360169 : Int) * 9) * (557814031603569806481951579 : Int) = (62253966702851017227347252 : Int) * 9 * 61979336844841089609105731 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH5)) = N3.frac (62253966702851017227347252) (557814031603569806481951579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (557814031603569806481951579 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (557814031603569806481951579 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (62253966702851017227347252 : Int) * 557814031603569806481951579 = (62253966702851017227347252 : Int) * 557814031603569806481951579 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH5)) = q11EdgeS005G028082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P02LogY ^ 2) 4 1 q11EdgeS005G028082P02LogH5 q11EdgeS005G028082P02LogH4 q11EdgeS005G028082P02LogH5_exact hBridge32
theorem q11EdgeS005G028082P02LogH3_exact : hsum (q11EdgeS005G028082P02LogY ^ 2) 3 3 = q11EdgeS005G028082P02LogH3 := by
  have hBridge1 : q11EdgeS005G028082P02LogY = N3.frac (174683796237) (2373707051789) := by simp only [q11EdgeS005G028082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (174683796237 : Int) * (174683796237 : Int) * (5634485167712826328100521 : Int) = (30514428667769735360169 : Int) * 2373707051789 * 2373707051789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) = N3.frac (30514428667769735360169) (5634485167712826328100521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P02LogY ^ 2) = (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) := pow_two q11EdgeS005G028082P02LogY
  have hBridge8 : (q11EdgeS005G028082P02LogY ^ 2) = N3.frac (30514428667769735360169) (5634485167712826328100521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P02LogH3 = N3.frac (350699155221787427132655219203590118729240748167975) (2444551579098539420830862318159250992327578796300957) := by simp only [q11EdgeS005G028082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P02LogH4 = N3.frac (62253966702851017227347252) (557814031603569806481951579) := by simp only [q11EdgeS005G028082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (557814031603569806481951579 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (349221654156934202975837474022750141761082685185851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30514428667769735360169 : Int) * (62253966702851017227347252 : Int) * (349221654156934202975837474022750141761082685185851 : Int) = (211071580693317736688249311548568138308294711732 : Int) * 5634485167712826328100521 * 557814031603569806481951579 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH4) = N3.frac (211071580693317736688249311548568138308294711732) (349221654156934202975837474022750141761082685185851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (349221654156934202975837474022750141761082685185851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2444551579098539420830862318159250992327578796300957 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 349221654156934202975837474022750141761082685185851 + (211071580693317736688249311548568138308294711732 : Int) * 7) * (2444551579098539420830862318159250992327578796300957 : Int) = (350699155221787427132655219203590118729240748167975 : Int) * 7 * 349221654156934202975837474022750141761082685185851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH4)) = N3.frac (350699155221787427132655219203590118729240748167975) (2444551579098539420830862318159250992327578796300957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2444551579098539420830862318159250992327578796300957 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2444551579098539420830862318159250992327578796300957 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (350699155221787427132655219203590118729240748167975 : Int) * 2444551579098539420830862318159250992327578796300957 = (350699155221787427132655219203590118729240748167975 : Int) * 2444551579098539420830862318159250992327578796300957 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH4)) = q11EdgeS005G028082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P02LogY ^ 2) 3 2 q11EdgeS005G028082P02LogH4 q11EdgeS005G028082P02LogH3 q11EdgeS005G028082P02LogH4_exact hBridge32
theorem q11EdgeS005G028082P02LogH2_exact : hsum (q11EdgeS005G028082P02LogY ^ 2) 2 4 = q11EdgeS005G028082P02LogH2 := by
  have hBridge1 : q11EdgeS005G028082P02LogY = N3.frac (174683796237) (2373707051789) := by simp only [q11EdgeS005G028082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (174683796237 : Int) * (174683796237 : Int) * (5634485167712826328100521 : Int) = (30514428667769735360169 : Int) * 2373707051789 * 2373707051789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) = N3.frac (30514428667769735360169) (5634485167712826328100521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P02LogY ^ 2) = (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) := pow_two q11EdgeS005G028082P02LogY
  have hBridge8 : (q11EdgeS005G028082P02LogY ^ 2) = N3.frac (30514428667769735360169) (5634485167712826328100521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P02LogH2 = N3.frac (13827296535919000016767569095359174583729961500868463348258562270696546437472) (68868948070698441620087033611421045182740696239781834599512253546894322492985) := by simp only [q11EdgeS005G028082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P02LogH3 = N3.frac (350699155221787427132655219203590118729240748167975) (2444551579098539420830862318159250992327578796300957) := by simp only [q11EdgeS005G028082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2444551579098539420830862318159250992327578796300957 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13773789614139688324017406722284209036548139247956366919902450709378864498597 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30514428667769735360169 : Int) * (350699155221787427132655219203590118729240748167975 : Int) * (13773789614139688324017406722284209036548139247956366919902450709378864498597 : Int) = (10701384355862338550032474614993109436364450582419285671222312263536387775 : Int) * 5634485167712826328100521 * 2444551579098539420830862318159250992327578796300957 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH3) = N3.frac (10701384355862338550032474614993109436364450582419285671222312263536387775) (13773789614139688324017406722284209036548139247956366919902450709378864498597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13773789614139688324017406722284209036548139247956366919902450709378864498597 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68868948070698441620087033611421045182740696239781834599512253546894322492985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13773789614139688324017406722284209036548139247956366919902450709378864498597 + (10701384355862338550032474614993109436364450582419285671222312263536387775 : Int) * 5) * (68868948070698441620087033611421045182740696239781834599512253546894322492985 : Int) = (13827296535919000016767569095359174583729961500868463348258562270696546437472 : Int) * 5 * 13773789614139688324017406722284209036548139247956366919902450709378864498597 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH3)) = N3.frac (13827296535919000016767569095359174583729961500868463348258562270696546437472) (68868948070698441620087033611421045182740696239781834599512253546894322492985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68868948070698441620087033611421045182740696239781834599512253546894322492985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68868948070698441620087033611421045182740696239781834599512253546894322492985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13827296535919000016767569095359174583729961500868463348258562270696546437472 : Int) * 68868948070698441620087033611421045182740696239781834599512253546894322492985 = (13827296535919000016767569095359174583729961500868463348258562270696546437472 : Int) * 68868948070698441620087033611421045182740696239781834599512253546894322492985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH3)) = q11EdgeS005G028082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P02LogY ^ 2) 2 3 q11EdgeS005G028082P02LogH3 q11EdgeS005G028082P02LogH2 q11EdgeS005G028082P02LogH3_exact hBridge32
theorem q11EdgeS005G028082P02LogH1_exact : hsum (q11EdgeS005G028082P02LogY ^ 2) 1 5 = q11EdgeS005G028082P02LogH1 := by
  have hBridge1 : q11EdgeS005G028082P02LogY = N3.frac (174683796237) (2373707051789) := by simp only [q11EdgeS005G028082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (174683796237 : Int) * (174683796237 : Int) * (5634485167712826328100521 : Int) = (30514428667769735360169 : Int) * 2373707051789 * 2373707051789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) = N3.frac (30514428667769735360169) (5634485167712826328100521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P02LogY ^ 2) = (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) := pow_two q11EdgeS005G028082P02LogY
  have hBridge8 : (q11EdgeS005G028082P02LogY ^ 2) = N3.frac (30514428667769735360169) (5634485167712826328100521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P02LogH1 = N3.frac (389306862581775435676919865102773954599771875225782815474441490352680417158187266120373795331670903489) (1164123199261005708035331810590898030400571605726476650179741644750335937257561012997014002501192035555) := by simp only [q11EdgeS005G028082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P02LogH2 = N3.frac (13827296535919000016767569095359174583729961500868463348258562270696546437472) (68868948070698441620087033611421045182740696239781834599512253546894322492985) := by simp only [q11EdgeS005G028082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68868948070698441620087033611421045182740696239781834599512253546894322492985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (388041066420335236011777270196966010133523868575492216726580548250111979085853670999004667500397345185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30514428667769735360169 : Int) * (13827296535919000016767569095359174583729961500868463348258562270696546437472 : Int) * (388041066420335236011777270196966010133523868575492216726580548250111979085853670999004667500397345185 : Int) = (421932053813399888380864968602648155416002216763532915953647367522812690777865040456375943757852768 : Int) * 5634485167712826328100521 * 68868948070698441620087033611421045182740696239781834599512253546894322492985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH2) = N3.frac (421932053813399888380864968602648155416002216763532915953647367522812690777865040456375943757852768) (388041066420335236011777270196966010133523868575492216726580548250111979085853670999004667500397345185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (388041066420335236011777270196966010133523868575492216726580548250111979085853670999004667500397345185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1164123199261005708035331810590898030400571605726476650179741644750335937257561012997014002501192035555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 388041066420335236011777270196966010133523868575492216726580548250111979085853670999004667500397345185 + (421932053813399888380864968602648155416002216763532915953647367522812690777865040456375943757852768 : Int) * 3) * (1164123199261005708035331810590898030400571605726476650179741644750335937257561012997014002501192035555 : Int) = (389306862581775435676919865102773954599771875225782815474441490352680417158187266120373795331670903489 : Int) * 3 * 388041066420335236011777270196966010133523868575492216726580548250111979085853670999004667500397345185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH2)) = N3.frac (389306862581775435676919865102773954599771875225782815474441490352680417158187266120373795331670903489) (1164123199261005708035331810590898030400571605726476650179741644750335937257561012997014002501192035555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1164123199261005708035331810590898030400571605726476650179741644750335937257561012997014002501192035555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1164123199261005708035331810590898030400571605726476650179741644750335937257561012997014002501192035555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (389306862581775435676919865102773954599771875225782815474441490352680417158187266120373795331670903489 : Int) * 1164123199261005708035331810590898030400571605726476650179741644750335937257561012997014002501192035555 = (389306862581775435676919865102773954599771875225782815474441490352680417158187266120373795331670903489 : Int) * 1164123199261005708035331810590898030400571605726476650179741644750335937257561012997014002501192035555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH2)) = q11EdgeS005G028082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P02LogY ^ 2) 1 4 q11EdgeS005G028082P02LogH2 q11EdgeS005G028082P02LogH1 q11EdgeS005G028082P02LogH2_exact hBridge32
theorem q11EdgeS005G028082P02LogH0_exact : hsum (q11EdgeS005G028082P02LogY ^ 2) 0 6 = q11EdgeS005G028082P02LogH0 := by
  have hBridge1 : q11EdgeS005G028082P02LogY = N3.frac (174683796237) (2373707051789) := by simp only [q11EdgeS005G028082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (174683796237 : Int) * (174683796237 : Int) * (5634485167712826328100521 : Int) = (30514428667769735360169 : Int) * 2373707051789 * 2373707051789 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) = N3.frac (30514428667769735360169) (5634485167712826328100521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P02LogY ^ 2) = (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) := pow_two q11EdgeS005G028082P02LogY
  have hBridge8 : (q11EdgeS005G028082P02LogY ^ 2) = N3.frac (30514428667769735360169) (5634485167712826328100521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P02LogH0 = N3.frac (2190371458704888170085841834547533263450067464325893084811739195208414806020787494969885813573238375291085852223603699899917932) (2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385) := by simp only [q11EdgeS005G028082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P02LogH1 = N3.frac (389306862581775435676919865102773954599771875225782815474441490352680417158187266120373795331670903489) (1164123199261005708035331810590898030400571605726476650179741644750335937257561012997014002501192035555) := by simp only [q11EdgeS005G028082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1164123199261005708035331810590898030400571605726476650179741644750335937257561012997014002501192035555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30514428667769735360169 : Int) * (389306862581775435676919865102773954599771875225782815474441490352680417158187266120373795331670903489 : Int) * (2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385 : Int) = (3959825496041607081420621462050036422048556675064940700217141027565408449604015262264567485252881588364355037624227684576547 : Int) * 5634485167712826328100521 * 1164123199261005708035331810590898030400571605726476650179741644750335937257561012997014002501192035555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH1) = N3.frac (3959825496041607081420621462050036422048556675064940700217141027565408449604015262264567485252881588364355037624227684576547) (2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385 + (3959825496041607081420621462050036422048556675064940700217141027565408449604015262264567485252881588364355037624227684576547 : Int) * 1) * (2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385 : Int) = (2190371458704888170085841834547533263450067464325893084811739195208414806020787494969885813573238375291085852223603699899917932 : Int) * 1 * 2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH1)) = N3.frac (2190371458704888170085841834547533263450067464325893084811739195208414806020787494969885813573238375291085852223603699899917932) (2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2190371458704888170085841834547533263450067464325893084811739195208414806020787494969885813573238375291085852223603699899917932 : Int) * 2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385 = (2190371458704888170085841834547533263450067464325893084811739195208414806020787494969885813573238375291085852223603699899917932 : Int) * 2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P02LogY ^ 2) * q11EdgeS005G028082P02LogH1)) = q11EdgeS005G028082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P02LogY ^ 2) 0 5 q11EdgeS005G028082P02LogH1 q11EdgeS005G028082P02LogH0 q11EdgeS005G028082P02LogH1_exact hBridge32
theorem q11EdgeS005G028082P02LogP0_exact : (q11EdgeS005G028082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P02LogP0 := by
  have hBridge1 : q11EdgeS005G028082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G028082P02LogP1_exact : (q11EdgeS005G028082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P02LogP1 := by
  have hBridge1 : q11EdgeS005G028082P02LogP1 = N3.frac (30514428667769735360169) (5634485167712826328100521) := by simp only [q11EdgeS005G028082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P02LogY = N3.frac (174683796237) (2373707051789) := by simp only [q11EdgeS005G028082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (174683796237 : Int) * (174683796237 : Int) * (5634485167712826328100521 : Int) = (30514428667769735360169 : Int) * 2373707051789 * 2373707051789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) = N3.frac (30514428667769735360169) (5634485167712826328100521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P02LogY ^ 2) = (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) := pow_two q11EdgeS005G028082P02LogY
  have hBridge10 : (q11EdgeS005G028082P02LogY ^ 2) = N3.frac (30514428667769735360169) (5634485167712826328100521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (30514428667769735360169 : Int) * (5634485167712826328100521 : Int) = (30514428667769735360169 : Int) * 1 * 5634485167712826328100521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P02LogP0 * (q11EdgeS005G028082P02LogY ^ 2)) = N3.frac (30514428667769735360169) (5634485167712826328100521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30514428667769735360169 : Int) * 5634485167712826328100521 = (30514428667769735360169 : Int) * 5634485167712826328100521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P02LogP0 * (q11EdgeS005G028082P02LogY ^ 2)) = q11EdgeS005G028082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P02LogY ^ 2) 0 q11EdgeS005G028082P02LogP0 q11EdgeS005G028082P02LogP1 q11EdgeS005G028082P02LogP0_exact hBridge19
theorem q11EdgeS005G028082P02LogP2_exact : (q11EdgeS005G028082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P02LogP2 := by
  have hBridge1 : q11EdgeS005G028082P02LogP2 = N3.frac (931130356920407466370281499654140500151708561) (31747423105175836634167043092977285614643880471441) := by simp only [q11EdgeS005G028082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P02LogP1 = N3.frac (30514428667769735360169) (5634485167712826328100521) := by simp only [q11EdgeS005G028082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P02LogY = N3.frac (174683796237) (2373707051789) := by simp only [q11EdgeS005G028082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (174683796237 : Int) * (174683796237 : Int) * (5634485167712826328100521 : Int) = (30514428667769735360169 : Int) * 2373707051789 * 2373707051789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) = N3.frac (30514428667769735360169) (5634485167712826328100521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P02LogY ^ 2) = (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) := pow_two q11EdgeS005G028082P02LogY
  have hBridge10 : (q11EdgeS005G028082P02LogY ^ 2) = N3.frac (30514428667769735360169) (5634485167712826328100521) := hBridge9.trans hBridge8
  have hInt11 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (31747423105175836634167043092977285614643880471441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30514428667769735360169 : Int) * (30514428667769735360169 : Int) * (31747423105175836634167043092977285614643880471441 : Int) = (931130356920407466370281499654140500151708561 : Int) * 5634485167712826328100521 * 5634485167712826328100521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P02LogP1 * (q11EdgeS005G028082P02LogY ^ 2)) = N3.frac (931130356920407466370281499654140500151708561) (31747423105175836634167043092977285614643880471441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31747423105175836634167043092977285614643880471441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (31747423105175836634167043092977285614643880471441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (931130356920407466370281499654140500151708561 : Int) * 31747423105175836634167043092977285614643880471441 = (931130356920407466370281499654140500151708561 : Int) * 31747423105175836634167043092977285614643880471441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P02LogP1 * (q11EdgeS005G028082P02LogY ^ 2)) = q11EdgeS005G028082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P02LogY ^ 2) 1 q11EdgeS005G028082P02LogP1 q11EdgeS005G028082P02LogP2 q11EdgeS005G028082P02LogP1_exact hBridge19
theorem q11EdgeS005G028082P02LogP3_exact : (q11EdgeS005G028082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P02LogP3 := by
  have hBridge1 : q11EdgeS005G028082P02LogP3 = N3.frac (28412910856642747389778575592698820848329210849624123375342055706809) (178880384599216731480745541847846870604521288934498271687044814407517720761) := by simp only [q11EdgeS005G028082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P02LogP2 = N3.frac (931130356920407466370281499654140500151708561) (31747423105175836634167043092977285614643880471441) := by simp only [q11EdgeS005G028082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P02LogY = N3.frac (174683796237) (2373707051789) := by simp only [q11EdgeS005G028082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (174683796237 : Int) * (174683796237 : Int) * (5634485167712826328100521 : Int) = (30514428667769735360169 : Int) * 2373707051789 * 2373707051789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) = N3.frac (30514428667769735360169) (5634485167712826328100521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P02LogY ^ 2) = (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) := pow_two q11EdgeS005G028082P02LogY
  have hBridge10 : (q11EdgeS005G028082P02LogY ^ 2) = N3.frac (30514428667769735360169) (5634485167712826328100521) := hBridge9.trans hBridge8
  have hInt11 : (31747423105175836634167043092977285614643880471441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (178880384599216731480745541847846870604521288934498271687044814407517720761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (931130356920407466370281499654140500151708561 : Int) * (30514428667769735360169 : Int) * (178880384599216731480745541847846870604521288934498271687044814407517720761 : Int) = (28412910856642747389778575592698820848329210849624123375342055706809 : Int) * 31747423105175836634167043092977285614643880471441 * 5634485167712826328100521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P02LogP2 * (q11EdgeS005G028082P02LogY ^ 2)) = N3.frac (28412910856642747389778575592698820848329210849624123375342055706809) (178880384599216731480745541847846870604521288934498271687044814407517720761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (178880384599216731480745541847846870604521288934498271687044814407517720761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (178880384599216731480745541847846870604521288934498271687044814407517720761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28412910856642747389778575592698820848329210849624123375342055706809 : Int) * 178880384599216731480745541847846870604521288934498271687044814407517720761 = (28412910856642747389778575592698820848329210849624123375342055706809 : Int) * 178880384599216731480745541847846870604521288934498271687044814407517720761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P02LogP2 * (q11EdgeS005G028082P02LogY ^ 2)) = q11EdgeS005G028082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P02LogY ^ 2) 2 q11EdgeS005G028082P02LogP2 q11EdgeS005G028082P02LogP3 q11EdgeS005G028082P02LogP2_exact hBridge19
theorem q11EdgeS005G028082P02LogP4_exact : (q11EdgeS005G028082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P02LogP4 := by
  have hBridge1 : q11EdgeS005G028082P02LogP4 = N3.frac (867003741578725400499986385336508311304359950115688067734501392695153305916656487480690721) (1007898873819052561069551351160950675671490567728551212276832592857433711911308236361051084416616481) := by simp only [q11EdgeS005G028082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P02LogP3 = N3.frac (28412910856642747389778575592698820848329210849624123375342055706809) (178880384599216731480745541847846870604521288934498271687044814407517720761) := by simp only [q11EdgeS005G028082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P02LogY = N3.frac (174683796237) (2373707051789) := by simp only [q11EdgeS005G028082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (174683796237 : Int) * (174683796237 : Int) * (5634485167712826328100521 : Int) = (30514428667769735360169 : Int) * 2373707051789 * 2373707051789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) = N3.frac (30514428667769735360169) (5634485167712826328100521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P02LogY ^ 2) = (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) := pow_two q11EdgeS005G028082P02LogY
  have hBridge10 : (q11EdgeS005G028082P02LogY ^ 2) = N3.frac (30514428667769735360169) (5634485167712826328100521) := hBridge9.trans hBridge8
  have hInt11 : (178880384599216731480745541847846870604521288934498271687044814407517720761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1007898873819052561069551351160950675671490567728551212276832592857433711911308236361051084416616481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28412910856642747389778575592698820848329210849624123375342055706809 : Int) * (30514428667769735360169 : Int) * (1007898873819052561069551351160950675671490567728551212276832592857433711911308236361051084416616481 : Int) = (867003741578725400499986385336508311304359950115688067734501392695153305916656487480690721 : Int) * 178880384599216731480745541847846870604521288934498271687044814407517720761 * 5634485167712826328100521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P02LogP3 * (q11EdgeS005G028082P02LogY ^ 2)) = N3.frac (867003741578725400499986385336508311304359950115688067734501392695153305916656487480690721) (1007898873819052561069551351160950675671490567728551212276832592857433711911308236361051084416616481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1007898873819052561069551351160950675671490567728551212276832592857433711911308236361051084416616481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1007898873819052561069551351160950675671490567728551212276832592857433711911308236361051084416616481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (867003741578725400499986385336508311304359950115688067734501392695153305916656487480690721 : Int) * 1007898873819052561069551351160950675671490567728551212276832592857433711911308236361051084416616481 = (867003741578725400499986385336508311304359950115688067734501392695153305916656487480690721 : Int) * 1007898873819052561069551351160950675671490567728551212276832592857433711911308236361051084416616481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P02LogP3 * (q11EdgeS005G028082P02LogY ^ 2)) = q11EdgeS005G028082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P02LogY ^ 2) 3 q11EdgeS005G028082P02LogP3 q11EdgeS005G028082P02LogP4 q11EdgeS005G028082P02LogP3_exact hBridge19
theorem q11EdgeS005G028082P02LogP5_exact : (q11EdgeS005G028082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P02LogP5 := by
  have hBridge1 : q11EdgeS005G028082P02LogP5 = N3.frac (26456123827093481635629811486643863449146115069163565420889825070243282527396879369922744165930498818561831291849) (5678991255087913150660834319702553836436412747145008166523433906963245188496580466773042197631131152474601291392154473286601) := by simp only [q11EdgeS005G028082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P02LogP4 = N3.frac (867003741578725400499986385336508311304359950115688067734501392695153305916656487480690721) (1007898873819052561069551351160950675671490567728551212276832592857433711911308236361051084416616481) := by simp only [q11EdgeS005G028082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P02LogY = N3.frac (174683796237) (2373707051789) := by simp only [q11EdgeS005G028082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (174683796237 : Int) * (174683796237 : Int) * (5634485167712826328100521 : Int) = (30514428667769735360169 : Int) * 2373707051789 * 2373707051789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) = N3.frac (30514428667769735360169) (5634485167712826328100521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P02LogY ^ 2) = (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) := pow_two q11EdgeS005G028082P02LogY
  have hBridge10 : (q11EdgeS005G028082P02LogY ^ 2) = N3.frac (30514428667769735360169) (5634485167712826328100521) := hBridge9.trans hBridge8
  have hInt11 : (1007898873819052561069551351160950675671490567728551212276832592857433711911308236361051084416616481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5678991255087913150660834319702553836436412747145008166523433906963245188496580466773042197631131152474601291392154473286601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (867003741578725400499986385336508311304359950115688067734501392695153305916656487480690721 : Int) * (30514428667769735360169 : Int) * (5678991255087913150660834319702553836436412747145008166523433906963245188496580466773042197631131152474601291392154473286601 : Int) = (26456123827093481635629811486643863449146115069163565420889825070243282527396879369922744165930498818561831291849 : Int) * 1007898873819052561069551351160950675671490567728551212276832592857433711911308236361051084416616481 * 5634485167712826328100521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P02LogP4 * (q11EdgeS005G028082P02LogY ^ 2)) = N3.frac (26456123827093481635629811486643863449146115069163565420889825070243282527396879369922744165930498818561831291849) (5678991255087913150660834319702553836436412747145008166523433906963245188496580466773042197631131152474601291392154473286601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5678991255087913150660834319702553836436412747145008166523433906963245188496580466773042197631131152474601291392154473286601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5678991255087913150660834319702553836436412747145008166523433906963245188496580466773042197631131152474601291392154473286601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26456123827093481635629811486643863449146115069163565420889825070243282527396879369922744165930498818561831291849 : Int) * 5678991255087913150660834319702553836436412747145008166523433906963245188496580466773042197631131152474601291392154473286601 = (26456123827093481635629811486643863449146115069163565420889825070243282527396879369922744165930498818561831291849 : Int) * 5678991255087913150660834319702553836436412747145008166523433906963245188496580466773042197631131152474601291392154473286601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P02LogP4 * (q11EdgeS005G028082P02LogY ^ 2)) = q11EdgeS005G028082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P02LogY ^ 2) 4 q11EdgeS005G028082P02LogP4 q11EdgeS005G028082P02LogP5 q11EdgeS005G028082P02LogP4_exact hBridge19
theorem q11EdgeS005G028082P02LogP6_exact : (q11EdgeS005G028082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P02LogP6 := by
  have hBridge1 : q11EdgeS005G028082P02LogP6 = N3.frac (807293503347527301313823831995085094620083097903227527889400134146867732595090667532590143703990747145000132491142289227310604568962481) (31998191994363694412061993550529740862767438992578371230602347607317938312526507468696180282296909460276698813241096246291077951961059642240370419121) := by simp only [q11EdgeS005G028082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P02LogP5 = N3.frac (26456123827093481635629811486643863449146115069163565420889825070243282527396879369922744165930498818561831291849) (5678991255087913150660834319702553836436412747145008166523433906963245188496580466773042197631131152474601291392154473286601) := by simp only [q11EdgeS005G028082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P02LogY = N3.frac (174683796237) (2373707051789) := by simp only [q11EdgeS005G028082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (174683796237 : Int) * (174683796237 : Int) * (5634485167712826328100521 : Int) = (30514428667769735360169 : Int) * 2373707051789 * 2373707051789 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) = N3.frac (30514428667769735360169) (5634485167712826328100521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P02LogY ^ 2) = (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) := pow_two q11EdgeS005G028082P02LogY
  have hBridge10 : (q11EdgeS005G028082P02LogY ^ 2) = N3.frac (30514428667769735360169) (5634485167712826328100521) := hBridge9.trans hBridge8
  have hInt11 : (5678991255087913150660834319702553836436412747145008166523433906963245188496580466773042197631131152474601291392154473286601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (31998191994363694412061993550529740862767438992578371230602347607317938312526507468696180282296909460276698813241096246291077951961059642240370419121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26456123827093481635629811486643863449146115069163565420889825070243282527396879369922744165930498818561831291849 : Int) * (30514428667769735360169 : Int) * (31998191994363694412061993550529740862767438992578371230602347607317938312526507468696180282296909460276698813241096246291077951961059642240370419121 : Int) = (807293503347527301313823831995085094620083097903227527889400134146867732595090667532590143703990747145000132491142289227310604568962481 : Int) * 5678991255087913150660834319702553836436412747145008166523433906963245188496580466773042197631131152474601291392154473286601 * 5634485167712826328100521 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P02LogP5 * (q11EdgeS005G028082P02LogY ^ 2)) = N3.frac (807293503347527301313823831995085094620083097903227527889400134146867732595090667532590143703990747145000132491142289227310604568962481) (31998191994363694412061993550529740862767438992578371230602347607317938312526507468696180282296909460276698813241096246291077951961059642240370419121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31998191994363694412061993550529740862767438992578371230602347607317938312526507468696180282296909460276698813241096246291077951961059642240370419121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (31998191994363694412061993550529740862767438992578371230602347607317938312526507468696180282296909460276698813241096246291077951961059642240370419121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (807293503347527301313823831995085094620083097903227527889400134146867732595090667532590143703990747145000132491142289227310604568962481 : Int) * 31998191994363694412061993550529740862767438992578371230602347607317938312526507468696180282296909460276698813241096246291077951961059642240370419121 = (807293503347527301313823831995085094620083097903227527889400134146867732595090667532590143703990747145000132491142289227310604568962481 : Int) * 31998191994363694412061993550529740862767438992578371230602347607317938312526507468696180282296909460276698813241096246291077951961059642240370419121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P02LogP5 * (q11EdgeS005G028082P02LogY ^ 2)) = q11EdgeS005G028082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P02LogY ^ 2) 5 q11EdgeS005G028082P02LogP5 q11EdgeS005G028082P02LogP6 q11EdgeS005G028082P02LogP5_exact hBridge19
def q11EdgeS005G028082P02LogPositive : QI := ⟨((-600001678443 : Rat) / 1099511627776), ((-600001678441 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P02LogPositive_exact : logPos q11EdgeS005G028082P02LogArgument q11EdgeS005G028082P02LogK = q11EdgeS005G028082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G028082P02LogArgument q11EdgeS005G028082P02LogK q11EdgeS005G028082P02LogDown q11EdgeS005G028082P02LogUp q11EdgeS005G028082P02LogY q11EdgeS005G028082P02LogH0 q11EdgeS005G028082P02LogP6 q11EdgeS005G028082P02LogPositive
    q11EdgeS005G028082P02LogDown_exact q11EdgeS005G028082P02LogUp_exact q11EdgeS005G028082P02LogY_exact q11EdgeS005G028082P02LogH0_exact q11EdgeS005G028082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P02LogDown = N3.frac (1274195424013) (1099511627776) := by simp only [q11EdgeS005G028082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P02LogUp = N3.frac (637097712007) (549755813888) := by simp only [q11EdgeS005G028082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P02LogY = N3.frac (174683796237) (2373707051789) := by simp only [q11EdgeS005G028082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G028082P02LogH0 = N3.frac (2190371458704888170085841834547533263450067464325893084811739195208414806020787494969885813573238375291085852223603699899917932) (2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385) := by simp only [q11EdgeS005G028082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P02LogP6 = N3.frac (807293503347527301313823831995085094620083097903227527889400134146867732595090667532590143703990747145000132491142289227310604568962481) (31998191994363694412061993550529740862767438992578371230602347607317938312526507468696180282296909460276698813241096246291077951961059642240370419121) := by simp only [q11EdgeS005G028082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1274195424013 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G028082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2373707051789 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2373707051789 ≤ (174683796237 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G028082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5189900711861343620782490315885473338863088521777195529803267436055077144932510674880359735765770495951286670291083392818552239524509987765 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (174683796237 : Int) * (2190371458704888170085841834547533263450067464325893084811739195208414806020787494969885813573238375291085852223603699899917932 : Int) * (5189900711861343620782490315885473338863088521777195529803267436055077144932510674880359735765770495951286670291083392818552239524509987765 : Int) = (382622401575745145019146993824711567683491224562207574190301209081373098722709123557597195909384541225576976572301482075156561326510421884 : Int) * 2373707051789 * 2186411633208846563004421213085483227028018907650828144111522054180849397571183479707621246087985493702721497185979472215341385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogH0) = N3.frac (382622401575745145019146993824711567683491224562207574190301209081373098722709123557597195909384541225576976572301482075156561326510421884) (5189900711861343620782490315885473338863088521777195529803267436055077144932510674880359735765770495951286670291083392818552239524509987765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (5189900711861343620782490315885473338863088521777195529803267436055077144932510674880359735765770495951286670291083392818552239524509987765 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5189900711861343620782490315885473338863088521777195529803267436055077144932510674880359735765770495951286670291083392818552239524509987765 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (382622401575745145019146993824711567683491224562207574190301209081373098722709123557597195909384541225576976572301482075156561326510421884 : Int) * (5189900711861343620782490315885473338863088521777195529803267436055077144932510674880359735765770495951286670291083392818552239524509987765 : Int) = (765244803151490290038293987649423135366982449124415148380602418162746197445418247115194391818769082451153953144602964150313122653020843768 : Int) * 1 * 5189900711861343620782490315885473338863088521777195529803267436055077144932510674880359735765770495951286670291083392818552239524509987765 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogH0)) = N3.frac (765244803151490290038293987649423135366982449124415148380602418162746197445418247115194391818769082451153953144602964150313122653020843768) (5189900711861343620782490315885473338863088521777195529803267436055077144932510674880359735765770495951286670291083392818552239524509987765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (31998191994363694412061993550529740862767438992578371230602347607317938312526507468696180282296909460276698813241096246291077951961059642240370419121 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (75954333981519427167873808431125883582521858850619125825320674393588821633401065731431699305656630704099665948152037686437989271284267054314780758446995182857469 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (174683796237 : Int) * (807293503347527301313823831995085094620083097903227527889400134146867732595090667532590143703990747145000132491142289227310604568962481 : Int) * (75954333981519427167873808431125883582521858850619125825320674393588821633401065731431699305656630704099665948152037686437989271284267054314780758446995182857469 : Int) = (141021093842213336500498504659543965854090460802135119426481207705471908832431021393803288219622468118010592637420702858757245824033923245501983997 : Int) * 2373707051789 * 31998191994363694412061993550529740862767438992578371230602347607317938312526507468696180282296909460276698813241096246291077951961059642240370419121 := by decide +kernel
  have hBridge31 : (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogP6) = N3.frac (141021093842213336500498504659543965854090460802135119426481207705471908832431021393803288219622468118010592637420702858757245824033923245501983997) (75954333981519427167873808431125883582521858850619125825320674393588821633401065731431699305656630704099665948152037686437989271284267054314780758446995182857469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2373707051789 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (174683796237 : Int) * (174683796237 : Int) * (5634485167712826328100521 : Int) = (30514428667769735360169 : Int) * 2373707051789 * 2373707051789 := by decide +kernel
  have hBridge36 : (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) = N3.frac (30514428667769735360169) (5634485167712826328100521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G028082P02LogY ^ 2) = (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogY) := pow_two q11EdgeS005G028082P02LogY
  have hBridge38 : (q11EdgeS005G028082P02LogY ^ 2) = N3.frac (30514428667769735360169) (5634485167712826328100521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5634485167712826328100521 - (30514428667769735360169 : Int) * 1) * (5634485167712826328100521 : Int) = (5603970739045056592740352 : Int) * 1 * 5634485167712826328100521 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G028082P02LogY ^ 2)) = N3.frac (5603970739045056592740352) (5634485167712826328100521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (75954333981519427167873808431125883582521858850619125825320674393588821633401065731431699305656630704099665948152037686437989271284267054314780758446995182857469 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5634485167712826328100521 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (75542991500831374334614513001803709936087638349373095863009549780284586593775533260001755221932344877135529063915185557300987899298230272922729653221045754134528 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5603970739045056592740352 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (141021093842213336500498504659543965854090460802135119426481207705471908832431021393803288219622468118010592637420702858757245824033923245501983997 : Int) * 5634485167712826328100521 * (75542991500831374334614513001803709936087638349373095863009549780284586593775533260001755221932344877135529063915185557300987899298230272922729653221045754134528 : Int) = (141021093842213336500498504659543965854090460802135119426481207705471908832431021393803288219622468118010592637420702858757245824033923245501983997 : Int) * 75954333981519427167873808431125883582521858850619125825320674393588821633401065731431699305656630704099665948152037686437989271284267054314780758446995182857469 * (5603970739045056592740352 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogP6) / ((1 : Rat) - (q11EdgeS005G028082P02LogY ^ 2))) = N3.frac (141021093842213336500498504659543965854090460802135119426481207705471908832431021393803288219622468118010592637420702858757245824033923245501983997) (75542991500831374334614513001803709936087638349373095863009549780284586593775533260001755221932344877135529063915185557300987899298230272922729653221045754134528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (75542991500831374334614513001803709936087638349373095863009549780284586593775533260001755221932344877135529063915185557300987899298230272922729653221045754134528 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (37771495750415687167307256500901854968043819174686547931504774890142293296887766630000877610966172438567764531957592778650493949649115136461364826610522877067264 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (141021093842213336500498504659543965854090460802135119426481207705471908832431021393803288219622468118010592637420702858757245824033923245501983997 : Int) * (37771495750415687167307256500901854968043819174686547931504774890142293296887766630000877610966172438567764531957592778650493949649115136461364826610522877067264 : Int) = (141021093842213336500498504659543965854090460802135119426481207705471908832431021393803288219622468118010592637420702858757245824033923245501983997 : Int) * 1 * 75542991500831374334614513001803709936087638349373095863009549780284586593775533260001755221932344877135529063915185557300987899298230272922729653221045754134528 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogP6) / ((1 : Rat) - (q11EdgeS005G028082P02LogY ^ 2)))) = N3.frac (141021093842213336500498504659543965854090460802135119426481207705471908832431021393803288219622468118010592637420702858757245824033923245501983997) (37771495750415687167307256500901854968043819174686547931504774890142293296887766630000877610966172438567764531957592778650493949649115136461364826610522877067264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G028082P02LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G028082P02LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G028082P02LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G028082P02LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((637097712007 : Int) * 1099511627776 - (1274195424013 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G028082P02LogUp - q11EdgeS005G028082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1274195424013 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1274195424013 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1274195424013 : Int) = (1 : Int) * 1099511627776 * (1274195424013 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G028082P02LogUp - q11EdgeS005G028082P02LogDown) / q11EdgeS005G028082P02LogDown) = N3.frac (1) (1274195424013) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5189900711861343620782490315885473338863088521777195529803267436055077144932510674880359735765770495951286670291083392818552239524509987765 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (37771495750415687167307256500901854968043819174686547931504774890142293296887766630000877610966172438567764531957592778650493949649115136461364826610522877067264 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((765244803151490290038293987649423135366982449124415148380602418162746197445418247115194391818769082451153953144602964150313122653020843768 : Int) * 37771495750415687167307256500901854968043819174686547931504774890142293296887766630000877610966172438567764531957592778650493949649115136461364826610522877067264 - (141021093842213336500498504659543965854090460802135119426481207705471908832431021393803288219622468118010592637420702858757245824033923245501983997 : Int) * 5189900711861343620782490315885473338863088521777195529803267436055077144932510674880359735765770495951286670291083392818552239524509987765) * (14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640 : Int) = (2144204742533568653408615862345459236382810975177943813977498631644038353820477599794947343581772240661655427884053255020795073685134997053956868569330384926824323 : Int) * 5189900711861343620782490315885473338863088521777195529803267436055077144932510674880359735765770495951286670291083392818552239524509987765 * 37771495750415687167307256500901854968043819174686547931504774890142293296887766630000877610966172438567764531957592778650493949649115136461364826610522877067264 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogP6) / ((1 : Rat) - (q11EdgeS005G028082P02LogY ^ 2))))) = N3.frac (2144204742533568653408615862345459236382810975177943813977498631644038353820477599794947343581772240661655427884053255020795073685134997053956868569330384926824323) (14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G028082P02LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1386835657492641406956986785206529060620963133073265166628774483938673297815493598227533138296315802464350637894027063348812119542590077165377183746819620864000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((2144204742533568653408615862345459236382810975177943813977498631644038353820477599794947343581772240661655427884053255020795073685134997053956868569330384926824323 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640) * (1386835657492641406956986785206529060620963133073265166628774483938673297815493598227533138296315802464350637894027063348812119542590077165377183746819620864000000000000000000000 : Int) = (-756793926683948346406823827492189540512766425887849014032099121254314840507003184699444902194249423356692172529408849367184442639181819786419551510000674552401480181554883575277 : Int) * 14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogP6) / ((1 : Rat) - (q11EdgeS005G028082P02LogY ^ 2))))) + ((q11EdgeS005G028082P02LogK : Rat) * L2.hi)) = N3.frac (-756793926683948346406823827492189540512766425887849014032099121254314840507003184699444902194249423356692172529408849367184442639181819786419551510000674552401480181554883575277) (1386835657492641406956986785206529060620963133073265166628774483938673297815493598227533138296315802464350637894027063348812119542590077165377183746819620864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5189900711861343620782490315885473338863088521777195529803267436055077144932510674880359735765770495951286670291083392818552239524509987765 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (37771495750415687167307256500901854968043819174686547931504774890142293296887766630000877610966172438567764531957592778650493949649115136461364826610522877067264 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((765244803151490290038293987649423135366982449124415148380602418162746197445418247115194391818769082451153953144602964150313122653020843768 : Int) * 37771495750415687167307256500901854968043819174686547931504774890142293296887766630000877610966172438567764531957592778650493949649115136461364826610522877067264 + (141021093842213336500498504659543965854090460802135119426481207705471908832431021393803288219622468118010592637420702858757245824033923245501983997 : Int) * 5189900711861343620782490315885473338863088521777195529803267436055077144932510674880359735765770495951286670291083392818552239524509987765) * (14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640 : Int) = (2144204742533677239650874366614564620231398824031651463632316275685996744350410813164748315468245469193584537184504123177125887626336240133241374690229421454502013 : Int) * 5189900711861343620782490315885473338863088521777195529803267436055077144932510674880359735765770495951286670291083392818552239524509987765 * 37771495750415687167307256500901854968043819174686547931504774890142293296887766630000877610966172438567764531957592778650493949649115136461364826610522877067264 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogP6) / ((1 : Rat) - (q11EdgeS005G028082P02LogY ^ 2))))) = N3.frac (2144204742533677239650874366614564620231398824031651463632316275685996744350410813164748315468245469193584537184504123177125887626336240133241374690229421454502013) (14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1274195424013 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((2144204742533677239650874366614564620231398824031651463632316275685996744350410813164748315468245469193584537184504123177125887626336240133241374690229421454502013 : Int) * 1274195424013 + (1 : Int) * 14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640) * (14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640 : Int) = (2144204742545089952010263340765158679411515210474862671835880327448737186949731556891976314431845870487833080312236591226032607868289214536223943132021951442823293 : Int) * 14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640 * 1274195424013 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogP6) / ((1 : Rat) - (q11EdgeS005G028082P02LogY ^ 2))))) + ((q11EdgeS005G028082P02LogUp - q11EdgeS005G028082P02LogDown) / q11EdgeS005G028082P02LogDown)) = N3.frac (2144204742545089952010263340765158679411515210474862671835880327448737186949731556891976314431845870487833080312236591226032607868289214536223943132021951442823293) (14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G028082P02LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1386835657492641406956986785206529060620963133073265166628774483938673297815493598227533138296315802464350637894027063348812119542590077165377183746819620864000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2144204742545089952010263340765158679411515210474862671835880327448737186949731556891976314431845870487833080312236591226032607868289214536223943132021951442823293 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640) * (1386835657492641406956986785206529060620963133073265166628774483938673297815493598227533138296315802464350637894027063348812119542590077165377183746819620864000000000000000000000 : Int) = (-756793926682849589748633147533501807569411101233292160544981490659398196021254579407150041948604337070268681022030718207012349864985396188888469858951396689515376030950153798163 : Int) * 14542025863910039559413293752847214162696870382254320953629338332704782919301790152550337880221976388848589344803673219780440170614909327537625458245051307670896640 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogP6) / ((1 : Rat) - (q11EdgeS005G028082P02LogY ^ 2))))) + ((q11EdgeS005G028082P02LogUp - q11EdgeS005G028082P02LogDown) / q11EdgeS005G028082P02LogDown)) + ((q11EdgeS005G028082P02LogK : Rat) * L2.lo)) = N3.frac (-756793926682849589748633147533501807569411101233292160544981490659398196021254579407150041948604337070268681022030718207012349864985396188888469858951396689515376030950153798163) (1386835657492641406956986785206529060620963133073265166628774483938673297815493598227533138296315802464350637894027063348812119542590077165377183746819620864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1386835657492641406956986785206529060620963133073265166628774483938673297815493598227533138296315802464350637894027063348812119542590077165377183746819620864000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-600001678443 : Int) * 1386835657492641406956986785206529060620963133073265166628774483938673297815493598227533138296315802464350637894027063348812119542590077165377183746819620864000000000000000000000 ≤ (-756793926683948346406823827492189540512766425887849014032099121254314840507003184699444902194249423356692172529408849367184442639181819786419551510000674552401480181554883575277 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-756793926683948346406823827492189540512766425887849014032099121254314840507003184699444902194249423356692172529408849367184442639181819786419551510000674552401480181554883575277 : Int) * 1099511627776 < ((-600001678443 : Int)+1) * 1386835657492641406956986785206529060620963133073265166628774483938673297815493598227533138296315802464350637894027063348812119542590077165377183746819620864000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogP6) / ((1 : Rat) - (q11EdgeS005G028082P02LogY ^ 2))))) + ((q11EdgeS005G028082P02LogK : Rat) * L2.hi))) = N3.frac (-600001678443) 1099511627776 := root129_rdn_cert (-600001678443 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1386835657492641406956986785206529060620963133073265166628774483938673297815493598227533138296315802464350637894027063348812119542590077165377183746819620864000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-600001678441 : Int)-1) * 1386835657492641406956986785206529060620963133073265166628774483938673297815493598227533138296315802464350637894027063348812119542590077165377183746819620864000000000000000000000 < (-756793926682849589748633147533501807569411101233292160544981490659398196021254579407150041948604337070268681022030718207012349864985396188888469858951396689515376030950153798163 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-756793926682849589748633147533501807569411101233292160544981490659398196021254579407150041948604337070268681022030718207012349864985396188888469858951396689515376030950153798163 : Int) * 1099511627776 ≤ (-600001678441 : Int) * 1386835657492641406956986785206529060620963133073265166628774483938673297815493598227533138296315802464350637894027063348812119542590077165377183746819620864000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogP6) / ((1 : Rat) - (q11EdgeS005G028082P02LogY ^ 2))))) + ((q11EdgeS005G028082P02LogUp - q11EdgeS005G028082P02LogDown) / q11EdgeS005G028082P02LogDown)) + ((q11EdgeS005G028082P02LogK : Rat) * L2.lo))) = N3.frac (-600001678441) 1099511627776 := root129_rup_cert (-600001678441 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G028082P02LogPositive.lo = N3.frac (-600001678443) (1099511627776) := by simp only [q11EdgeS005G028082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G028082P02LogPositive.hi = N3.frac (-600001678441) (1099511627776) := by simp only [q11EdgeS005G028082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-600001678443 : Int) * 1099511627776 = (-600001678443 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogP6) / ((1 : Rat) - (q11EdgeS005G028082P02LogY ^ 2))))) + ((q11EdgeS005G028082P02LogK : Rat) * L2.hi))) = q11EdgeS005G028082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-600001678441 : Int) * 1099511627776 = (-600001678441 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082P02LogY * q11EdgeS005G028082P02LogP6) / ((1 : Rat) - (q11EdgeS005G028082P02LogY ^ 2))))) + ((q11EdgeS005G028082P02LogUp - q11EdgeS005G028082P02LogDown) / q11EdgeS005G028082P02LogDown)) + ((q11EdgeS005G028082P02LogK : Rat) * L2.lo))) = q11EdgeS005G028082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G028082P02LogValue : QI := ⟨((-600001678443 : Rat) / 1099511627776), ((-600001678441 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P02LogValue_exact : logI q11EdgeS005G028082P02LogArgument = q11EdgeS005G028082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G028082P02LogArgument q11EdgeS005G028082P02LogK q11EdgeS005G028082P02LogPositive q11EdgeS005G028082P02LogValue q11EdgeS005G028082P02LogK_exact q11EdgeS005G028082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P02LogArgument = N3.frac (150453618138647689215692200614221181959462921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (259654837031674863180278301880710348025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 259654837031674863180278301880710348025000000 < (150453618138647689215692200614221181959462921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G028082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P02LogPositive.lo = N3.frac (-600001678443) (1099511627776) := by simp only [q11EdgeS005G028082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G028082P02LogPositive.hi = N3.frac (-600001678441) (1099511627776) := by simp only [q11EdgeS005G028082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G028082P02LogValue.lo = N3.frac (-600001678443) (1099511627776) := by simp only [q11EdgeS005G028082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G028082P02LogValue.hi = N3.frac (-600001678441) (1099511627776) := by simp only [q11EdgeS005G028082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-600001678443 : Int) * 1099511627776 = (-600001678443 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082P02LogPositive.lo = q11EdgeS005G028082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-600001678441 : Int) * 1099511627776 = (-600001678441 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G028082P02LogPositive.hi = q11EdgeS005G028082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G028082P02AtanMagnitude : Rat := ((7281448542058098577411 : Rat) / 9870872568725000000000)
def q11EdgeS005G028082P02AtanReduced : Rat := ((7281448542058098577411 : Rat) / 9870872568725000000000)
def q11EdgeS005G028082P02AtanRatio : Rat := ((-486823537942605690356 : Rat) / 61327835901074295732233)
def q11EdgeS005G028082P02AtanDown : Rat := ((-8727980253 : Rat) / 1099511627776)
def q11EdgeS005G028082P02AtanUp : Rat := ((-2181995063 : Rat) / 274877906944)
def q11EdgeS005G028082P02AtanIndex : Nat := 3
theorem q11EdgeS005G028082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G028082P02AtanArgument = q11EdgeS005G028082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G028082P02AtanArgument = N3.frac (-7281448542058098577411) (9870872568725000000000) := by simp only [q11EdgeS005G028082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-7281448542058098577411 : Int) * 1 < (0 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G028082P02AtanArgument) = N3.frac (7281448542058098577411) (9870872568725000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-7281448542058098577411) (9870872568725000000000))
  have hBridge8 : q11EdgeS005G028082P02AtanMagnitude = N3.frac (7281448542058098577411) (9870872568725000000000) := by simp only [q11EdgeS005G028082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7281448542058098577411 : Int) * 9870872568725000000000 = (7281448542058098577411 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G028082P02AtanArgument) = q11EdgeS005G028082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G028082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082P02AtanMagnitude = q11EdgeS005G028082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G028082P02AtanMagnitude = N3.frac (7281448542058098577411) (9870872568725000000000) := by simp only [q11EdgeS005G028082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (7281448542058098577411 : Int) * 1 ≤ (1 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G028082P02AtanReduced = N3.frac (7281448542058098577411) (9870872568725000000000) := by simp only [q11EdgeS005G028082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7281448542058098577411 : Int) * 9870872568725000000000 = (7281448542058098577411 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082P02AtanMagnitude = q11EdgeS005G028082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G028082P02AtanIndex_exact : atIdx q11EdgeS005G028082P02AtanReduced = q11EdgeS005G028082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G028082P02AtanReduced = N3.frac (7281448542058098577411) (9870872568725000000000) := by simp only [q11EdgeS005G028082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 9870872568725000000000 ≤ (7281448542058098577411 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 9870872568725000000000 ≤ (7281448542058098577411 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 9870872568725000000000 ≤ (7281448542058098577411 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G028082P02AtanIndex]
theorem q11EdgeS005G028082P02AtanRatio_exact : (q11EdgeS005G028082P02AtanReduced - (q11EdgeS005G028082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082P02AtanReduced * ((q11EdgeS005G028082P02AtanIndex : Rat) / 4)) = q11EdgeS005G028082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G028082P02AtanReduced = N3.frac (7281448542058098577411) (9870872568725000000000) := by simp only [q11EdgeS005G028082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G028082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G028082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G028082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G028082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((7281448542058098577411 : Int) * 4 - (3 : Int) * 9870872568725000000000) * (9870872568725000000000 : Int) = (-121705884485651422589 : Int) * 9870872568725000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082P02AtanReduced - ((q11EdgeS005G028082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-121705884485651422589) (9870872568725000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (39483490274900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7281448542058098577411 : Int) * (3 : Int) * (39483490274900000000000 : Int) = (21844345626174295732233 : Int) * 9870872568725000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P02AtanReduced * ((q11EdgeS005G028082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (21844345626174295732233) (39483490274900000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (39483490274900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (39483490274900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 39483490274900000000000 + (21844345626174295732233 : Int) * 1) * (39483490274900000000000 : Int) = (61327835901074295732233 : Int) * 1 * 39483490274900000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G028082P02AtanReduced * ((q11EdgeS005G028082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (61327835901074295732233) (39483490274900000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (39483490274900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61327835901074295732233 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (61327835901074295732233 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-121705884485651422589 : Int) * 39483490274900000000000 * (61327835901074295732233 : Int) = (-486823537942605690356 : Int) * 9870872568725000000000 * (61327835901074295732233 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G028082P02AtanReduced - ((q11EdgeS005G028082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P02AtanReduced * ((q11EdgeS005G028082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-486823537942605690356) (61327835901074295732233) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G028082P02AtanRatio = N3.frac (-486823537942605690356) (61327835901074295732233) := by simp only [q11EdgeS005G028082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (61327835901074295732233 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (61327835901074295732233 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-486823537942605690356 : Int) * 61327835901074295732233 = (-486823537942605690356 : Int) * 61327835901074295732233 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082P02AtanReduced - ((q11EdgeS005G028082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P02AtanReduced * ((q11EdgeS005G028082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082P02AtanDown_exact : rdn q11EdgeS005G028082P02AtanRatio = q11EdgeS005G028082P02AtanDown := by
  have hBridge1 : q11EdgeS005G028082P02AtanRatio = N3.frac (-486823537942605690356) (61327835901074295732233) := by simp only [q11EdgeS005G028082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (61327835901074295732233 : Nat) := by decide +kernel
  have hInt3 : (-8727980253 : Int) * 61327835901074295732233 ≤ (-486823537942605690356 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-486823537942605690356 : Int) * 1099511627776 < ((-8727980253 : Int)+1) * 61327835901074295732233 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G028082P02AtanRatio) = N3.frac (-8727980253) 1099511627776 := root129_rdn_cert (-8727980253 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P02AtanDown = N3.frac (-8727980253) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-8727980253 : Int) * 1099511627776 = (-8727980253 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G028082P02AtanRatio) = q11EdgeS005G028082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G028082P02AtanUp_exact : rup q11EdgeS005G028082P02AtanRatio = q11EdgeS005G028082P02AtanUp := by
  have hBridge1 : q11EdgeS005G028082P02AtanRatio = N3.frac (-486823537942605690356) (61327835901074295732233) := by simp only [q11EdgeS005G028082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (61327835901074295732233 : Nat) := by decide +kernel
  have hInt3 : ((-8727980252 : Int)-1) * 61327835901074295732233 < (-486823537942605690356 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-486823537942605690356 : Int) * 1099511627776 ≤ (-8727980252 : Int) * 61327835901074295732233 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G028082P02AtanRatio) = N3.frac (-8727980252) 1099511627776 := root129_rup_cert (-8727980252 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P02AtanUp = N3.frac (-2181995063) (274877906944) := by simp only [q11EdgeS005G028082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-8727980252 : Int) * 274877906944 = (-2181995063 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G028082P02AtanRatio) = q11EdgeS005G028082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G028082P02AtanH0 : Rat := ((994145322165165268297614317787892130781435005085929418464811686854806137390346811259166635526764872878101288680017172248997 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G028082P02AtanH1 : Rat := ((822323918959801369582432338786681677040246152219109028788358638478532479360803047228010301894630921 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G028082P02AtanH2 : Rat := ((136041100932074075836736550593676737062794930596836086676589175705263063957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G028082P02AtanH3 : Rat := ((16075730143499296553980032427899715754162771309751 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G028082P02AtanH4 : Rat := ((13297498417007250100271855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G028082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P02AtanP1 : Rat := ((76177639296757944009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G028082P02AtanP2 : Rat := ((5803032728826960146264906834448778992081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G028082P02AtanP3 : Rat := ((442061334043861125113180790538227522908482465269388852392729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G028082P02AtanP4 : Rat := ((33675188851836875571737705719864760766424287494499746007769180146841238260710561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G028082P02AtanP5 : Rat := ((2565296389605433801977662066735330811335778408162934772402006321790326479549543581329652205792979049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G028082P02AtanP6 : Rat := ((195418223056638170958471000793200972160480557693506169620634546194655074732383755609290923378181533787441533068452067441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G028082P02AtanH6_exact : hsum (-q11EdgeS005G028082P02AtanDown ^ 2) 6 0 = q11EdgeS005G028082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G028082P02AtanDown = N3.frac (-8727980253) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8727980253 : Int) * (-8727980253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76177639296757944009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P02AtanDown ^ 2) = (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) := pow_two q11EdgeS005G028082P02AtanDown
  have hBridge8 : (q11EdgeS005G028082P02AtanDown ^ 2) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P02AtanDown ^ 2)) = N3.frac (-76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G028082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G028082P02AtanH5_exact : hsum (-q11EdgeS005G028082P02AtanDown ^ 2) 5 1 = q11EdgeS005G028082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G028082P02AtanDown = N3.frac (-8727980253) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8727980253 : Int) * (-8727980253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76177639296757944009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P02AtanDown ^ 2) = (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) := pow_two q11EdgeS005G028082P02AtanDown
  have hBridge8 : (q11EdgeS005G028082P02AtanDown ^ 2) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P02AtanDown ^ 2)) = N3.frac (-76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-76177639296757944009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH6)) = q11EdgeS005G028082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P02AtanDown ^ 2) 5 0 q11EdgeS005G028082P02AtanH6 q11EdgeS005G028082P02AtanH5 q11EdgeS005G028082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1e729df007252f48 : q11EdgeS005G028082P02AtanH4 = N3.frac (13297498417007250100271855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P02AtanH4_exact : hsum (-q11EdgeS005G028082P02AtanDown ^ 2) 4 2 = q11EdgeS005G028082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G028082P02AtanDown = N3.frac (-8727980253) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8727980253 : Int) * (-8727980253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76177639296757944009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P02AtanDown ^ 2) = (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) := pow_two q11EdgeS005G028082P02AtanDown
  have hBridge8 : (q11EdgeS005G028082P02AtanDown ^ 2) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P02AtanDown ^ 2)) = N3.frac (-76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P02AtanH4 = N3.frac (13297498417007250100271855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1e729df007252f48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-76177639296757944009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-76177639296757944009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH5) = N3.frac (-76177639296757944009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-76177639296757944009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297498417007250100271855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH5)) = N3.frac (13297498417007250100271855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297498417007250100271855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297498417007250100271855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH5)) = q11EdgeS005G028082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P02AtanDown ^ 2) 4 1 q11EdgeS005G028082P02AtanH5 q11EdgeS005G028082P02AtanH4 q11EdgeS005G028082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_661936c2abdf487e : q11EdgeS005G028082P02AtanH3 = N3.frac (16075730143499296553980032427899715754162771309751) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P02AtanH3_exact : hsum (-q11EdgeS005G028082P02AtanDown ^ 2) 3 3 = q11EdgeS005G028082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G028082P02AtanDown = N3.frac (-8727980253) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8727980253 : Int) * (-8727980253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76177639296757944009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P02AtanDown ^ 2) = (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) := pow_two q11EdgeS005G028082P02AtanDown
  have hBridge8 : (q11EdgeS005G028082P02AtanDown ^ 2) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P02AtanDown ^ 2)) = N3.frac (-76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P02AtanH3 = N3.frac (16075730143499296553980032427899715754162771309751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_661936c2abdf487e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P02AtanH4 = N3.frac (13297498417007250100271855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1e729df007252f48
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-76177639296757944009 : Int) * (13297498417007250100271855 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-112552448662220894357247425628208864640951855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH4) = N3.frac (-112552448662220894357247425628208864640951855) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-112552448662220894357247425628208864640951855 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075730143499296553980032427899715754162771309751 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH4)) = N3.frac (16075730143499296553980032427899715754162771309751) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075730143499296553980032427899715754162771309751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075730143499296553980032427899715754162771309751 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH4)) = q11EdgeS005G028082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P02AtanDown ^ 2) 3 2 q11EdgeS005G028082P02AtanH4 q11EdgeS005G028082P02AtanH3 q11EdgeS005G028082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_54e63bb8a700f8dd : q11EdgeS005G028082P02AtanH2 = N3.frac (136041100932074075836736550593676737062794930596836086676589175705263063957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P02AtanH2_exact : hsum (-q11EdgeS005G028082P02AtanDown ^ 2) 2 4 = q11EdgeS005G028082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G028082P02AtanDown = N3.frac (-8727980253) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8727980253 : Int) * (-8727980253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76177639296757944009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P02AtanDown ^ 2) = (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) := pow_two q11EdgeS005G028082P02AtanDown
  have hBridge8 : (q11EdgeS005G028082P02AtanDown ^ 2) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P02AtanDown ^ 2)) = N3.frac (-76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P02AtanH2 = N3.frac (136041100932074075836736550593676737062794930596836086676589175705263063957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_54e63bb8a700f8dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P02AtanH3 = N3.frac (16075730143499296553980032427899715754162771309751) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_661936c2abdf487e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-76177639296757944009 : Int) * (16075730143499296553980032427899715754162771309751 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-1224611172303508235471392705597731184265892517314619754900358853731759 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH3) = N3.frac (-1224611172303508235471392705597731184265892517314619754900358853731759) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-1224611172303508235471392705597731184265892517314619754900358853731759 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136041100932074075836736550593676737062794930596836086676589175705263063957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH3)) = N3.frac (136041100932074075836736550593676737062794930596836086676589175705263063957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136041100932074075836736550593676737062794930596836086676589175705263063957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136041100932074075836736550593676737062794930596836086676589175705263063957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH3)) = q11EdgeS005G028082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P02AtanDown ^ 2) 2 3 q11EdgeS005G028082P02AtanH3 q11EdgeS005G028082P02AtanH2 q11EdgeS005G028082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c312c595434a6296 : q11EdgeS005G028082P02AtanH1 = N3.frac (822323918959801369582432338786681677040246152219109028788358638478532479360803047228010301894630921) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P02AtanH1_exact : hsum (-q11EdgeS005G028082P02AtanDown ^ 2) 1 5 = q11EdgeS005G028082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G028082P02AtanDown = N3.frac (-8727980253) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8727980253 : Int) * (-8727980253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76177639296757944009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P02AtanDown ^ 2) = (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) := pow_two q11EdgeS005G028082P02AtanDown
  have hBridge8 : (q11EdgeS005G028082P02AtanDown ^ 2) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P02AtanDown ^ 2)) = N3.frac (-76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P02AtanH1 = N3.frac (822323918959801369582432338786681677040246152219109028788358638478532479360803047228010301894630921) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c312c595434a6296
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P02AtanH2 = N3.frac (136041100932074075836736550593676737062794930596836086676589175705263063957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_54e63bb8a700f8dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-76177639296757944009 : Int) * (136041100932074075836736550593676737062794930596836086676589175705263063957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-10363289916337379883672696198629027265029629400762547084126844340705021581188176943367191983613 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH2) = N3.frac (-10363289916337379883672696198629027265029629400762547084126844340705021581188176943367191983613) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-10363289916337379883672696198629027265029629400762547084126844340705021581188176943367191983613 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822323918959801369582432338786681677040246152219109028788358638478532479360803047228010301894630921 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH2)) = N3.frac (822323918959801369582432338786681677040246152219109028788358638478532479360803047228010301894630921) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822323918959801369582432338786681677040246152219109028788358638478532479360803047228010301894630921 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822323918959801369582432338786681677040246152219109028788358638478532479360803047228010301894630921 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH2)) = q11EdgeS005G028082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P02AtanDown ^ 2) 1 4 q11EdgeS005G028082P02AtanH2 q11EdgeS005G028082P02AtanH1 q11EdgeS005G028082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_28fbf8d78f6dd1d7 : q11EdgeS005G028082P02AtanH0 = N3.frac (994145322165165268297614317787892130781435005085929418464811686854806137390346811259166635526764872878101288680017172248997) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P02AtanH0_exact : hsum (-q11EdgeS005G028082P02AtanDown ^ 2) 0 6 = q11EdgeS005G028082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G028082P02AtanDown = N3.frac (-8727980253) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8727980253 : Int) * (-8727980253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76177639296757944009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P02AtanDown ^ 2) = (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) := pow_two q11EdgeS005G028082P02AtanDown
  have hBridge8 : (q11EdgeS005G028082P02AtanDown ^ 2) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P02AtanDown ^ 2)) = N3.frac (-76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P02AtanH0 = N3.frac (994145322165165268297614317787892130781435005085929418464811686854806137390346811259166635526764872878101288680017172248997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_28fbf8d78f6dd1d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P02AtanH1 = N3.frac (822323918959801369582432338786681677040246152219109028788358638478532479360803047228010301894630921) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c312c595434a6296
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-76177639296757944009 : Int) * (822323918959801369582432338786681677040246152219109028788358638478532479360803047228010301894630921 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-20880898294538719914563433267440835501725153321633974992165413343197086137048673246825486088192224721432529490612700763 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH1) = N3.frac (-20880898294538719914563433267440835501725153321633974992165413343197086137048673246825486088192224721432529490612700763) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-20880898294538719914563433267440835501725153321633974992165413343197086137048673246825486088192224721432529490612700763 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994145322165165268297614317787892130781435005085929418464811686854806137390346811259166635526764872878101288680017172248997 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH1)) = N3.frac (994145322165165268297614317787892130781435005085929418464811686854806137390346811259166635526764872878101288680017172248997) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994145322165165268297614317787892130781435005085929418464811686854806137390346811259166635526764872878101288680017172248997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994145322165165268297614317787892130781435005085929418464811686854806137390346811259166635526764872878101288680017172248997 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P02AtanDown ^ 2)) * q11EdgeS005G028082P02AtanH1)) = q11EdgeS005G028082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P02AtanDown ^ 2) 0 5 q11EdgeS005G028082P02AtanH1 q11EdgeS005G028082P02AtanH0 q11EdgeS005G028082P02AtanH1_exact hBridge33
theorem q11EdgeS005G028082P02AtanP0_exact : (q11EdgeS005G028082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G028082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aff52a2ae2246ea0 : q11EdgeS005G028082P02AtanP1 = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P02AtanP1_exact : (q11EdgeS005G028082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G028082P02AtanP1 = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aff52a2ae2246ea0
  have hBridge2 : q11EdgeS005G028082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P02AtanDown = N3.frac (-8727980253) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8727980253 : Int) * (-8727980253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76177639296757944009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P02AtanDown ^ 2) = (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) := pow_two q11EdgeS005G028082P02AtanDown
  have hBridge10 : (q11EdgeS005G028082P02AtanDown ^ 2) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (76177639296757944009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76177639296757944009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P02AtanP0 * (q11EdgeS005G028082P02AtanDown ^ 2)) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76177639296757944009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (76177639296757944009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P02AtanP0 * (q11EdgeS005G028082P02AtanDown ^ 2)) = q11EdgeS005G028082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P02AtanDown ^ 2) 0 q11EdgeS005G028082P02AtanP0 q11EdgeS005G028082P02AtanP1 q11EdgeS005G028082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0b0264568274e226 : q11EdgeS005G028082P02AtanP2 = N3.frac (5803032728826960146264906834448778992081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P02AtanP2_exact : (q11EdgeS005G028082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G028082P02AtanP2 = N3.frac (5803032728826960146264906834448778992081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b0264568274e226
  have hBridge2 : q11EdgeS005G028082P02AtanP1 = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aff52a2ae2246ea0
  have hBridge3 : q11EdgeS005G028082P02AtanDown = N3.frac (-8727980253) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8727980253 : Int) * (-8727980253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76177639296757944009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P02AtanDown ^ 2) = (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) := pow_two q11EdgeS005G028082P02AtanDown
  have hBridge10 : (q11EdgeS005G028082P02AtanDown ^ 2) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76177639296757944009 : Int) * (76177639296757944009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5803032728826960146264906834448778992081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P02AtanP1 * (q11EdgeS005G028082P02AtanDown ^ 2)) = N3.frac (5803032728826960146264906834448778992081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5803032728826960146264906834448778992081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5803032728826960146264906834448778992081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P02AtanP1 * (q11EdgeS005G028082P02AtanDown ^ 2)) = q11EdgeS005G028082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P02AtanDown ^ 2) 1 q11EdgeS005G028082P02AtanP1 q11EdgeS005G028082P02AtanP2 q11EdgeS005G028082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1b3898bc2f1ec293 : q11EdgeS005G028082P02AtanP3 = N3.frac (442061334043861125113180790538227522908482465269388852392729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P02AtanP3_exact : (q11EdgeS005G028082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G028082P02AtanP3 = N3.frac (442061334043861125113180790538227522908482465269388852392729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1b3898bc2f1ec293
  have hBridge2 : q11EdgeS005G028082P02AtanP2 = N3.frac (5803032728826960146264906834448778992081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0b0264568274e226
  have hBridge3 : q11EdgeS005G028082P02AtanDown = N3.frac (-8727980253) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8727980253 : Int) * (-8727980253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76177639296757944009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P02AtanDown ^ 2) = (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) := pow_two q11EdgeS005G028082P02AtanDown
  have hBridge10 : (q11EdgeS005G028082P02AtanDown ^ 2) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5803032728826960146264906834448778992081 : Int) * (76177639296757944009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (442061334043861125113180790538227522908482465269388852392729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P02AtanP2 * (q11EdgeS005G028082P02AtanDown ^ 2)) = N3.frac (442061334043861125113180790538227522908482465269388852392729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (442061334043861125113180790538227522908482465269388852392729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (442061334043861125113180790538227522908482465269388852392729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P02AtanP2 * (q11EdgeS005G028082P02AtanDown ^ 2)) = q11EdgeS005G028082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P02AtanDown ^ 2) 2 q11EdgeS005G028082P02AtanP2 q11EdgeS005G028082P02AtanP3 q11EdgeS005G028082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_14b9bccf3504354c : q11EdgeS005G028082P02AtanP4 = N3.frac (33675188851836875571737705719864760766424287494499746007769180146841238260710561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P02AtanP4_exact : (q11EdgeS005G028082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G028082P02AtanP4 = N3.frac (33675188851836875571737705719864760766424287494499746007769180146841238260710561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_14b9bccf3504354c
  have hBridge2 : q11EdgeS005G028082P02AtanP3 = N3.frac (442061334043861125113180790538227522908482465269388852392729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1b3898bc2f1ec293
  have hBridge3 : q11EdgeS005G028082P02AtanDown = N3.frac (-8727980253) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8727980253 : Int) * (-8727980253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76177639296757944009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P02AtanDown ^ 2) = (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) := pow_two q11EdgeS005G028082P02AtanDown
  have hBridge10 : (q11EdgeS005G028082P02AtanDown ^ 2) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (442061334043861125113180790538227522908482465269388852392729 : Int) * (76177639296757944009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (33675188851836875571737705719864760766424287494499746007769180146841238260710561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P02AtanP3 * (q11EdgeS005G028082P02AtanDown ^ 2)) = N3.frac (33675188851836875571737705719864760766424287494499746007769180146841238260710561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33675188851836875571737705719864760766424287494499746007769180146841238260710561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (33675188851836875571737705719864760766424287494499746007769180146841238260710561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P02AtanP3 * (q11EdgeS005G028082P02AtanDown ^ 2)) = q11EdgeS005G028082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P02AtanDown ^ 2) 3 q11EdgeS005G028082P02AtanP3 q11EdgeS005G028082P02AtanP4 q11EdgeS005G028082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6239c1bcb4b92d48 : q11EdgeS005G028082P02AtanP5 = N3.frac (2565296389605433801977662066735330811335778408162934772402006321790326479549543581329652205792979049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P02AtanP5_exact : (q11EdgeS005G028082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G028082P02AtanP5 = N3.frac (2565296389605433801977662066735330811335778408162934772402006321790326479549543581329652205792979049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6239c1bcb4b92d48
  have hBridge2 : q11EdgeS005G028082P02AtanP4 = N3.frac (33675188851836875571737705719864760766424287494499746007769180146841238260710561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_14b9bccf3504354c
  have hBridge3 : q11EdgeS005G028082P02AtanDown = N3.frac (-8727980253) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8727980253 : Int) * (-8727980253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76177639296757944009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P02AtanDown ^ 2) = (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) := pow_two q11EdgeS005G028082P02AtanDown
  have hBridge10 : (q11EdgeS005G028082P02AtanDown ^ 2) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33675188851836875571737705719864760766424287494499746007769180146841238260710561 : Int) * (76177639296757944009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2565296389605433801977662066735330811335778408162934772402006321790326479549543581329652205792979049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P02AtanP4 * (q11EdgeS005G028082P02AtanDown ^ 2)) = N3.frac (2565296389605433801977662066735330811335778408162934772402006321790326479549543581329652205792979049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2565296389605433801977662066735330811335778408162934772402006321790326479549543581329652205792979049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2565296389605433801977662066735330811335778408162934772402006321790326479549543581329652205792979049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P02AtanP4 * (q11EdgeS005G028082P02AtanDown ^ 2)) = q11EdgeS005G028082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P02AtanDown ^ 2) 4 q11EdgeS005G028082P02AtanP4 q11EdgeS005G028082P02AtanP5 q11EdgeS005G028082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_190b0655919401ab : q11EdgeS005G028082P02AtanP6 = N3.frac (195418223056638170958471000793200972160480557693506169620634546194655074732383755609290923378181533787441533068452067441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P02AtanP6_exact : (q11EdgeS005G028082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G028082P02AtanP6 = N3.frac (195418223056638170958471000793200972160480557693506169620634546194655074732383755609290923378181533787441533068452067441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_190b0655919401ab
  have hBridge2 : q11EdgeS005G028082P02AtanP5 = N3.frac (2565296389605433801977662066735330811335778408162934772402006321790326479549543581329652205792979049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6239c1bcb4b92d48
  have hBridge3 : q11EdgeS005G028082P02AtanDown = N3.frac (-8727980253) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8727980253 : Int) * (-8727980253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (76177639296757944009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P02AtanDown ^ 2) = (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanDown) := pow_two q11EdgeS005G028082P02AtanDown
  have hBridge10 : (q11EdgeS005G028082P02AtanDown ^ 2) = N3.frac (76177639296757944009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2565296389605433801977662066735330811335778408162934772402006321790326479549543581329652205792979049 : Int) * (76177639296757944009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (195418223056638170958471000793200972160480557693506169620634546194655074732383755609290923378181533787441533068452067441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P02AtanP5 * (q11EdgeS005G028082P02AtanDown ^ 2)) = N3.frac (195418223056638170958471000793200972160480557693506169620634546194655074732383755609290923378181533787441533068452067441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (195418223056638170958471000793200972160480557693506169620634546194655074732383755609290923378181533787441533068452067441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (195418223056638170958471000793200972160480557693506169620634546194655074732383755609290923378181533787441533068452067441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P02AtanP5 * (q11EdgeS005G028082P02AtanDown ^ 2)) = q11EdgeS005G028082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P02AtanDown ^ 2) 5 q11EdgeS005G028082P02AtanP5 q11EdgeS005G028082P02AtanP6 q11EdgeS005G028082P02AtanP5_exact hBridge19
def q11EdgeS005G028082P02AtanSeries : QI := ⟨((-136366167091322311290752707877441539013824212427732411654925446070669780905980514724798618766894447583910138411723196787009749400251977195679981906267783968013 : Rat) / (5005 * 2 ^ 520)), ((-136366167075697959796421165446059723104400227414949484893809090769270368327756741589429240040436660002004158592649007812530661234207920067013114773714174855923 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G028082P02AtanShifted : QI := ⟨((1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651 : Rat) / (477313995361328125 * 2 ^ 520)), ((1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G028082P02AtanPositive : QI := ⟨((1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651 : Rat) / (477313995361328125 * 2 ^ 520)), ((1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G028082P02AtanValue : QI := ⟨((-698809154671 : Rat) / 1099511627776), ((-698809154669 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8c1f28360b8e1a45 : q11EdgeS005G028082P02AtanSeries.lo = N3.frac (-136366167091322311290752707877441539013824212427732411654925446070669780905980514724798618766894447583910138411723196787009749400251977195679981906267783968013) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cd9e76e1d67d61ae : q11EdgeS005G028082P02AtanSeries.hi = N3.frac (-136366167075697959796421165446059723104400227414949484893809090769270368327756741589429240040436660002004158592649007812530661234207920067013114773714174855923) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P02AtanSeries_exact : atser q11EdgeS005G028082P02AtanRatio = q11EdgeS005G028082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G028082P02AtanRatio q11EdgeS005G028082P02AtanDown q11EdgeS005G028082P02AtanUp q11EdgeS005G028082P02AtanH0 q11EdgeS005G028082P02AtanP6 q11EdgeS005G028082P02AtanSeries
    q11EdgeS005G028082P02AtanDown_exact q11EdgeS005G028082P02AtanUp_exact q11EdgeS005G028082P02AtanH0_exact q11EdgeS005G028082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P02AtanDown = N3.frac (-8727980253) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P02AtanUp = N3.frac (-2181995063) (274877906944) := by simp only [q11EdgeS005G028082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P02AtanH0 = N3.frac (994145322165165268297614317787892130781435005085929418464811686854806137390346811259166635526764872878101288680017172248997) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_28fbf8d78f6dd1d7
  have hBridge7 : q11EdgeS005G028082P02AtanP6 = N3.frac (195418223056638170958471000793200972160480557693506169620634546194655074732383755609290923378181533787441533068452067441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_190b0655919401ab
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-8727980253 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-8727980253 : Int) * (994145322165165268297614317787892130781435005085929418464811686854806137390346811259166635526764872878101288680017172248997 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-8676880740469885666183024692662789159954458183392946532512649978232367645286151921491524460114052063454123323733042315090145415056241 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanH0) = N3.frac (-8676880740469885666183024692662789159954458183392946532512649978232367645286151921491524460114052063454123323733042315090145415056241) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G028082P02AtanDown) = N3.frac (8727980253) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-8727980253) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (8727980253 : Int) * (195418223056638170958471000793200972160480557693506169620634546194655074732383755609290923378181533787441533068452067441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1705606391914687256691572977996205421677077054539349074782566820516565786410484678575869162576904477946042000013496141902072242573 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G028082P02AtanDown) * q11EdgeS005G028082P02AtanP6) = N3.frac (1705606391914687256691572977996205421677077054539349074782566820516565786410484678575869162576904477946042000013496141902072242573) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1705606391914687256691572977996205421677077054539349074782566820516565786410484678575869162576904477946042000013496141902072242573 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1705606391914687256691572977996205421677077054539349074782566820516565786410484678575869162576904477946042000013496141902072242573 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G028082P02AtanDown) * q11EdgeS005G028082P02AtanP6) / (13 : Rat)) = N3.frac (1705606391914687256691572977996205421677077054539349074782566820516565786410484678575869162576904477946042000013496141902072242573) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-8676880740469885666183024692662789159954458183392946532512649978232367645286151921491524460114052063454123323733042315090145415056241 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1705606391914687256691572977996205421677077054539349074782566820516565786410484678575869162576904477946042000013496141902072242573 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-136366167091322311290752707877441539013824212427732411654925446070669780905980514724798618766894447583910138411723196787009749400251977195679981906267783968013 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanH0) - (((-q11EdgeS005G028082P02AtanDown) * q11EdgeS005G028082P02AtanP6) / (13 : Rat))) = N3.frac (-136366167091322311290752707877441539013824212427732411654925446070669780905980514724798618766894447583910138411723196787009749400251977195679981906267783968013) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-8676880740469885666183024692662789159954458183392946532512649978232367645286151921491524460114052063454123323733042315090145415056241 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1705606391914687256691572977996205421677077054539349074782566820516565786410484678575869162576904477946042000013496141902072242573 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-136366167091322311290752706564124617239515024775221218597847271379320448910681727142222166969138792047836935908303941602793301381799637185287952641672157186803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanH0) + (((-q11EdgeS005G028082P02AtanDown) * q11EdgeS005G028082P02AtanP6) / (13 : Rat))) = N3.frac (-136366167091322311290752706564124617239515024775221218597847271379320448910681727142222166969138792047836935908303941602793301381799637185287952641672157186803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-2181995063 : Int) * 1099511627776 - (-8727980253 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G028082P02AtanUp - q11EdgeS005G028082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-136366167091322311290752706564124617239515024775221218597847271379320448910681727142222166969138792047836935908303941602793301381799637185287952641672157186803 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-136366167075697959796421165446059723104400227414949484893809090769270368327756741589429240040436660002004158592649007812530661234207920067013114773714174855923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanH0) + (((-q11EdgeS005G028082P02AtanDown) * q11EdgeS005G028082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P02AtanUp - q11EdgeS005G028082P02AtanDown)) = N3.frac (-136366167075697959796421165446059723104400227414949484893809090769270368327756741589429240040436660002004158592649007812530661234207920067013114773714174855923) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G028082P02AtanSeries.lo = N3.frac (-136366167091322311290752707877441539013824212427732411654925446070669780905980514724798618766894447583910138411723196787009749400251977195679981906267783968013) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c1f28360b8e1a45
  have hBridge53 : q11EdgeS005G028082P02AtanSeries.hi = N3.frac (-136366167075697959796421165446059723104400227414949484893809090769270368327756741589429240040436660002004158592649007812530661234207920067013114773714174855923) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd9e76e1d67d61ae
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-136366167091322311290752707877441539013824212427732411654925446070669780905980514724798618766894447583910138411723196787009749400251977195679981906267783968013 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-136366167091322311290752707877441539013824212427732411654925446070669780905980514724798618766894447583910138411723196787009749400251977195679981906267783968013 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanH0) - (((-q11EdgeS005G028082P02AtanDown) * q11EdgeS005G028082P02AtanP6) / (13 : Rat))) = q11EdgeS005G028082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-136366167075697959796421165446059723104400227414949484893809090769270368327756741589429240040436660002004158592649007812530661234207920067013114773714174855923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-136366167075697959796421165446059723104400227414949484893809090769270368327756741589429240040436660002004158592649007812530661234207920067013114773714174855923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G028082P02AtanDown * q11EdgeS005G028082P02AtanH0) + (((-q11EdgeS005G028082P02AtanDown) * q11EdgeS005G028082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P02AtanUp - q11EdgeS005G028082P02AtanDown)) = q11EdgeS005G028082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8d82171f22a666f3 : q11EdgeS005G028082P02AtanShifted.lo = N3.frac (1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe016abafe171dad : q11EdgeS005G028082P02AtanShifted.hi = N3.frac (1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P02AtanShifted_exact : atanS q11EdgeS005G028082P02AtanReduced = q11EdgeS005G028082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G028082P02AtanReduced q11EdgeS005G028082P02AtanRatio q11EdgeS005G028082P02AtanIndex q11EdgeS005G028082P02AtanSeries q11EdgeS005G028082P02AtanShifted
    q11EdgeS005G028082P02AtanIndex_exact q11EdgeS005G028082P02AtanRatio_exact q11EdgeS005G028082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P02AtanSeries.lo = N3.frac (-136366167091322311290752707877441539013824212427732411654925446070669780905980514724798618766894447583910138411723196787009749400251977195679981906267783968013) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c1f28360b8e1a45
  have hBridge9 : q11EdgeS005G028082P02AtanSeries.hi = N3.frac (-136366167075697959796421165446059723104400227414949484893809090769270368327756741589429240040436660002004158592649007812530661234207920067013114773714174855923) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd9e76e1d67d61ae
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-136366167091322311290752707877441539013824212427732411654925446070669780905980514724798618766894447583910138411723196787009749400251977195679981906267783968013 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G028082P02AtanSeries.lo) = N3.frac (1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-136366167075697959796421165446059723104400227414949484893809090769270368327756741589429240040436660002004158592649007812530661234207920067013114773714174855923 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G028082P02AtanSeries.hi) = N3.frac (1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G028082P02AtanShifted.lo = N3.frac (1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d82171f22a666f3
  have hBridge21 : q11EdgeS005G028082P02AtanShifted.hi = N3.frac (1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe016abafe171dad
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G028082P02AtanSeries.lo) = q11EdgeS005G028082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G028082P02AtanSeries.hi) = q11EdgeS005G028082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G028082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5a6b7faca95dcc4a : q11EdgeS005G028082P02AtanPositive.lo = N3.frac (1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c185b21714830004 : q11EdgeS005G028082P02AtanPositive.hi = N3.frac (1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P02AtanPositive_exact : atanP q11EdgeS005G028082P02AtanMagnitude = q11EdgeS005G028082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082P02AtanMagnitude q11EdgeS005G028082P02AtanReduced q11EdgeS005G028082P02AtanShifted q11EdgeS005G028082P02AtanPositive
    q11EdgeS005G028082P02AtanReduced_exact q11EdgeS005G028082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P02AtanMagnitude = N3.frac (7281448542058098577411) (9870872568725000000000) := by simp only [q11EdgeS005G028082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (7281448542058098577411 : Int) * 1 ≤ (1 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G028082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P02AtanShifted.lo = N3.frac (1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8d82171f22a666f3
  have hBridge10 : q11EdgeS005G028082P02AtanShifted.hi = N3.frac (1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe016abafe171dad
  have hBridge11 : q11EdgeS005G028082P02AtanPositive.lo = N3.frac (1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a6b7faca95dcc4a
  have hBridge12 : q11EdgeS005G028082P02AtanPositive.hi = N3.frac (1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c185b21714830004
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G028082P02AtanShifted.lo = q11EdgeS005G028082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G028082P02AtanShifted.hi = q11EdgeS005G028082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G028082P02AtanValue_exact : atanI q11EdgeS005G028082P02AtanArgument = q11EdgeS005G028082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G028082P02AtanArgument q11EdgeS005G028082P02AtanMagnitude q11EdgeS005G028082P02AtanPositive q11EdgeS005G028082P02AtanValue
    q11EdgeS005G028082P02AtanMagnitude_exact q11EdgeS005G028082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P02AtanArgument = N3.frac (-7281448542058098577411) (9870872568725000000000) := by simp only [q11EdgeS005G028082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-7281448542058098577411 : Int) * 1 < (0 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G028082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P02AtanPositive.lo = N3.frac (1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a6b7faca95dcc4a
  have hBridge10 : q11EdgeS005G028082P02AtanPositive.hi = N3.frac (1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c185b21714830004
  have hBridge11 : (-q11EdgeS005G028082P02AtanPositive.hi) = N3.frac (-1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-698809154671 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 868213708859408971990612248461778379481838174040350013832846149852518624371272017104647518155084093846657586410560407013150727756132020193767717307242877171383878386697895936 rfl
  have hInt14 : (-1041263566973506924226255088784519362352515270312614957046582101248624310294912207667416380642194032801107855998057139745132393694387168261607104355417045312479415561782494589 : Int) * 1099511627776 < ((-698809154671 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 770118290392610033950989194800434996202591170004203913303541179879596340729267597614429163054030936807361198995283408526962509145083619029423210751239810828616121613302104063 rfl
  have hBridge15 : (rdn (-q11EdgeS005G028082P02AtanPositive.hi)) = N3.frac (-698809154671) 1099511627776 := root129_rdn_cert (-698809154671 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G028082P02AtanPositive.lo) = N3.frac (-1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-698809154669 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (-1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 868213710660774193036968536780921073151262987433657150516565284376303304463820336433854687370177423385190378017883359370480582037147857737650029676127582649802289994293837823 rfl
  have hInt19 : (-1041263566972016869951551996345262821413072998911926393386214791951061898570322533867712668127039154008121683768306556191979377395587535428516821447213643745665854455501355651 : Int) * 1099511627776 ≤ (-698809154669 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 770118288591244812904632906481292302533166356610896776619822045355811660636719278285221993838937607268828407387960456169632654864067781485540898382355105350197710005706162176 rfl
  have hBridge20 : (rup (-q11EdgeS005G028082P02AtanPositive.lo)) = N3.frac (-698809154669) 1099511627776 := root129_rup_cert (-698809154669 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G028082P02AtanValue.lo = N3.frac (-698809154671) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G028082P02AtanValue.hi = N3.frac (-698809154669) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-698809154671 : Int) * 1099511627776 = (-698809154671 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G028082P02AtanPositive.hi)) = q11EdgeS005G028082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-698809154669 : Int) * 1099511627776 = (-698809154669 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G028082P02AtanPositive.lo)) = q11EdgeS005G028082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G028082P02 : EV := ⟨⟨((102167709655 : Rat) / 549755813888), ((204335419313 : Rat) / 1099511627776)⟩, ⟨((-600001678443 : Rat) / 2199023255552), ((-600001678441 : Rat) / 2199023255552)⟩, ⟨((-698809154671 : Rat) / 1099511627776), ((-698809154669 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G028082P02AtU_exact : edge q11EdgeS005G028082P02U q11EdgeS005G028082Y = q11EdgeS005G028082P02 := by
  refine q11Edge082_exact q11EdgeS005G028082P02U q11EdgeS005G028082Y q11EdgeS005G028082P02LogArgument q11EdgeS005G028082P02AtanArgument q11EdgeS005G028082P02LogValue q11EdgeS005G028082P02AtanValue q11EdgeS005G028082P02
    q11EdgeS005G028082P02LogArgument_exact q11EdgeS005G028082P02AtanArgument_exact q11EdgeS005G028082P02LogValue_exact q11EdgeS005G028082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P02U = N3.frac (-7281448542058098577411) (16113808892737770805000) := by simp only [q11EdgeS005G028082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-7281448542058098577411 : Int) * 1 < (0 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge19 : q11EdgeS005G028082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3222761778547554161 ≤ (1974174513745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G028082P02LogValue.lo = N3.frac (-600001678443) (1099511627776) := by simp only [q11EdgeS005G028082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G028082P02LogValue.hi = N3.frac (-600001678441) (1099511627776) := by simp only [q11EdgeS005G028082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-600001678443 : Int) * (2199023255552 : Int) = (-600001678443 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P02LogValue.lo) = N3.frac (-600001678443) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-600001678441 : Int) * (2199023255552 : Int) = (-600001678441 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P02LogValue.hi) = N3.frac (-600001678441) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G028082P02AtanValue.lo = N3.frac (-698809154671) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G028082P02AtanValue.hi = N3.frac (-698809154669) (1099511627776) := by simp only [q11EdgeS005G028082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-600001678441 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2799024933993 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P02LogValue.hi) - (1 : Rat)) = N3.frac (-2799024933993) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-7281448542058098577411 : Int) * (-2799024933993 : Int) * (35434640490650981125846319759360000 : Int) = (20380956024807595455008911475832123 : Int) * 16113808892737770805000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P02LogValue.hi) - (1 : Rat))) = N3.frac (20380956024807595455008911475832123) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1974174513745000000 : Int) * (-698809154671 : Int) * (55366625766642158009134874624 : Int) = (-21555800361299623757076484375 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G028082Y * q11EdgeS005G028082P02AtanValue.lo) = N3.frac (-21555800361299623757076484375) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (35434640490650981125846319759360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((20380956024807595455008911475832123 : Int) * 55366625766642158009134874624 + (-21555800361299623757076484375 : Int) * 35434640490650981125846319759360000) * (35434640490650981125846319759360000 : Int) = (6585243793575836250479961475832123 : Int) * 35434640490650981125846319759360000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P02AtanValue.lo)) = N3.frac (6585243793575836250479961475832123) (35434640490650981125846319759360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-600001678443 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2799024933995 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P02LogValue.lo) - (1 : Rat)) = N3.frac (-2799024933995) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7086928098130196225169263951872000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-7281448542058098577411 : Int) * (-2799024933995 : Int) * (7086928098130196225169263951872000 : Int) = (4076191204964431670418605534597389 : Int) * 16113808892737770805000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P02LogValue.lo) - (1 : Rat))) = N3.frac (4076191204964431670418605534597389) (7086928098130196225169263951872000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1974174513745000000 : Int) * (-698809154669 : Int) * (55366625766642158009134874624 : Int) = (-21555800361237930803521953125 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G028082Y * q11EdgeS005G028082P02AtanValue.hi) = N3.frac (-21555800361237930803521953125) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7086928098130196225169263951872000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (7086928098130196225169263951872000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((4076191204964431670418605534597389 : Int) * 55366625766642158009134874624 + (-21555800361237930803521953125 : Int) * 7086928098130196225169263951872000) * (7086928098130196225169263951872000 : Int) = (1317048758725976527567795534597389 : Int) * 7086928098130196225169263951872000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P02AtanValue.hi)) = N3.frac (1317048758725976527567795534597389) (7086928098130196225169263951872000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (35434640490650981125846319759360000 : Nat) := by decide +kernel
  have hInt79 : (204335419310 : Int) * 35434640490650981125846319759360000 ≤ (6585243793575836250479961475832123 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (6585243793575836250479961475832123 : Int) * 1099511627776 < ((204335419310 : Int)+1) * 35434640490650981125846319759360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P02AtanValue.lo))) = N3.frac (204335419310) 1099511627776 := root129_rdn_cert (204335419310 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7086928098130196225169263951872000 : Nat) := by decide +kernel
  have hInt83 : ((204335419313 : Int)-1) * 7086928098130196225169263951872000 < (1317048758725976527567795534597389 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1317048758725976527567795534597389 : Int) * 1099511627776 ≤ (204335419313 : Int) * 7086928098130196225169263951872000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P02AtanValue.hi))) = N3.frac (204335419313) 1099511627776 := root129_rup_cert (204335419313 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G028082P02.g.lo = N3.frac (102167709655) (549755813888) := by simp only [q11EdgeS005G028082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (204335419310 : Int) * 549755813888 = (102167709655 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P02AtanValue.lo))) = q11EdgeS005G028082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G028082P02.g.hi = N3.frac (204335419313) (1099511627776) := by simp only [q11EdgeS005G028082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (204335419313 : Int) * 1099511627776 = (204335419313 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G028082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P02AtanValue.hi))) = q11EdgeS005G028082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G028082P02.l.lo = N3.frac (-600001678443) (2199023255552) := by simp only [q11EdgeS005G028082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-600001678443 : Int) * 2199023255552 = (-600001678443 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P02LogValue.lo) = q11EdgeS005G028082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G028082P02.l.hi = N3.frac (-600001678441) (2199023255552) := by simp only [q11EdgeS005G028082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-600001678441 : Int) * 2199023255552 = (-600001678441 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P02LogValue.hi) = q11EdgeS005G028082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G028082P02.a.lo = N3.frac (-698809154671) (1099511627776) := by simp only [q11EdgeS005G028082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-698809154671 : Int) * 1099511627776 = (-698809154671 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G028082P02AtanValue.lo = q11EdgeS005G028082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G028082P02.a.hi = N3.frac (-698809154669) (1099511627776) := by simp only [q11EdgeS005G028082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-698809154669 : Int) * 1099511627776 = (-698809154669 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G028082P02AtanValue.hi = q11EdgeS005G028082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G028082P02_exact : edge (q11EdgeS005G028082X - pinnedEdge 2) q11EdgeS005G028082Y = q11EdgeS005G028082P02 := by
  rw [q11EdgeS005G028082P02U_exact]
  exact q11EdgeS005G028082P02AtU_exact

end Li2Lean.P0.Q11Data
end
