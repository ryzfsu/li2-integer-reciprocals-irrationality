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

def q11EdgeS005G028082P06U : Rat := ((-15338352988426983979911 : Rat) / 16113808892737770805000)
def q11EdgeS005G028082P06LogArgument : Rat := ((332699197665594670000499977967236637251567921 : Rat) / 259654837031674863180278301880710348025000000)
def q11EdgeS005G028082P06AtanArgument : Rat := ((-15338352988426983979911 : Rat) / 9870872568725000000000)
theorem q11EdgeS005G028082P06U_exact : q11EdgeS005G028082X - pinnedEdge 6 = q11EdgeS005G028082P06U := by
  have hBridge1 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((775455904310786825089 : Int) * 32 - (32 : Int) * 16113808892737770805000) * (16113808892737770805000 : Int) = (-15338352988426983979911 : Int) * 16113808892737770805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082X - pinnedEdge 6) = N3.frac (-15338352988426983979911) (16113808892737770805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G028082P06U = N3.frac (-15338352988426983979911) (16113808892737770805000) := by simp only [q11EdgeS005G028082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-15338352988426983979911 : Int) * 16113808892737770805000 = (-15338352988426983979911 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G028082X - pinnedEdge 6) = q11EdgeS005G028082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G028082P06LogArgument_exact : q11EdgeS005G028082P06U ^ 2 + q11EdgeS005G028082Y ^ 2 = q11EdgeS005G028082P06LogArgument := by
  have hBridge1 : q11EdgeS005G028082P06U = N3.frac (-15338352988426983979911) (16113808892737770805000) := by simp only [q11EdgeS005G028082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-15338352988426983979911 : Int) * (-15338352988426983979911 : Int) * (259654837031674863180278301880710348025000000 : Int) = (235265072397586990152374352967236637251567921 : Int) * 16113808892737770805000 * 16113808892737770805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P06U * q11EdgeS005G028082P06U) = N3.frac (235265072397586990152374352967236637251567921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P06U ^ 2) = (q11EdgeS005G028082P06U * q11EdgeS005G028082P06U) := pow_two q11EdgeS005G028082P06U
  have hBridge8 : (q11EdgeS005G028082P06U ^ 2) = N3.frac (235265072397586990152374352967236637251567921) (259654837031674863180278301880710348025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((235265072397586990152374352967236637251567921 : Int) * 10386193481266994527211132075228413921 + (3897365010720307193925025000000000000 : Int) * 259654837031674863180278301880710348025000000) * (259654837031674863180278301880710348025000000 : Int) = (332699197665594670000499977967236637251567921 : Int) * 259654837031674863180278301880710348025000000 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G028082P06U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = N3.frac (332699197665594670000499977967236637251567921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082P06LogArgument = N3.frac (332699197665594670000499977967236637251567921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (332699197665594670000499977967236637251567921 : Int) * 259654837031674863180278301880710348025000000 = (332699197665594670000499977967236637251567921 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G028082P06U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = q11EdgeS005G028082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G028082P06AtanArgument_exact : q11EdgeS005G028082P06U / q11EdgeS005G028082Y = q11EdgeS005G028082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G028082P06U = N3.frac (-15338352988426983979911) (16113808892737770805000) := by simp only [q11EdgeS005G028082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1974174513745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-15338352988426983979911 : Int) * 3222761778547554161 * (9870872568725000000000 : Int) = (-15338352988426983979911 : Int) * 16113808892737770805000 * (1974174513745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P06U / q11EdgeS005G028082Y) = N3.frac (-15338352988426983979911) (9870872568725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G028082P06AtanArgument = N3.frac (-15338352988426983979911) (9870872568725000000000) := by simp only [q11EdgeS005G028082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-15338352988426983979911 : Int) * 9870872568725000000000 = (-15338352988426983979911 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P06U / q11EdgeS005G028082Y) = q11EdgeS005G028082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G028082P06LogK : Int := 0
def q11EdgeS005G028082P06LogDown : Rat := ((1408818878811 : Rat) / 1099511627776)
def q11EdgeS005G028082P06LogUp : Rat := ((352204719703 : Rat) / 274877906944)
def q11EdgeS005G028082P06LogY : Rat := ((309307251035 : Rat) / 2508330506587)
theorem q11EdgeS005G028082P06LogK_exact : logRed q11EdgeS005G028082P06LogArgument = q11EdgeS005G028082P06LogK := by
  have hBridge1 : q11EdgeS005G028082P06LogArgument = N3.frac (332699197665594670000499977967236637251567921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (259654837031674863180278301880710348025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (11699167330379232323110620801698475069230481 : Int) * 332699197665594670000499977967236637251567921 + (-14990298769970120199799882192812845498500967 : Int) * 259654837031674863180278301880710348025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G028082P06LogArgument.num = (332699197665594670000499977967236637251567921 : Int) ∧ q11EdgeS005G028082P06LogArgument.den = (259654837031674863180278301880710348025000000 : Nat) := N3.canonical hInt2 (11699167330379232323110620801698475069230481) (-14990298769970120199799882192812845498500967) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 332699197665594670000499977967236637251567921 := by decide +kernel
  have hInt6 : (332699197665594670000499977967236637251567921 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 332699197665594670000499977967236637251567921 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 259654837031674863180278301880710348025000000 := by decide +kernel
  have hInt9 : (259654837031674863180278301880710348025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 259654837031674863180278301880710348025000000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (332699197665594670000499977967236637251567921 : Int) * 1 * (259654837031674863180278301880710348025000000 : Int) = (332699197665594670000499977967236637251567921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P06LogArgument / pow2z (0 : Int)) = N3.frac (332699197665594670000499977967236637251567921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (259654837031674863180278301880710348025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (332699197665594670000499977967236637251567921 : Int) * 3 ≤ (4 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G028082P06LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (259654837031674863180278301880710348025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 259654837031674863180278301880710348025000000 ≤ (332699197665594670000499977967236637251567921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G028082P06LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 147 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G028082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G028082P06LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 332699197665594670000499977967236637251567921 : Int) - (Nat.log2 259654837031674863180278301880710348025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G028082P06LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G028082P06LogDown_exact : rdn (q11EdgeS005G028082P06LogArgument / pow2z q11EdgeS005G028082P06LogK) = q11EdgeS005G028082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G028082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G028082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P06LogArgument = N3.frac (332699197665594670000499977967236637251567921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (332699197665594670000499977967236637251567921 : Int) * 1 * (259654837031674863180278301880710348025000000 : Int) = (332699197665594670000499977967236637251567921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P06LogArgument / pow2z q11EdgeS005G028082P06LogK) = N3.frac (332699197665594670000499977967236637251567921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259654837031674863180278301880710348025000000 : Nat) := by decide +kernel
  have hInt17 : (1408818878811 : Int) * 259654837031674863180278301880710348025000000 ≤ (332699197665594670000499977967236637251567921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (332699197665594670000499977967236637251567921 : Int) * 1099511627776 < ((1408818878811 : Int)+1) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G028082P06LogArgument / pow2z q11EdgeS005G028082P06LogK)) = N3.frac (1408818878811) 1099511627776 := root129_rdn_cert (1408818878811 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082P06LogDown = N3.frac (1408818878811) (1099511627776) := by simp only [q11EdgeS005G028082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1408818878811 : Int) * 1099511627776 = (1408818878811 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G028082P06LogArgument / pow2z q11EdgeS005G028082P06LogK)) = q11EdgeS005G028082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082P06LogUp_exact : rup (q11EdgeS005G028082P06LogArgument / pow2z q11EdgeS005G028082P06LogK) = q11EdgeS005G028082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G028082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G028082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P06LogArgument = N3.frac (332699197665594670000499977967236637251567921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (332699197665594670000499977967236637251567921 : Int) * 1 * (259654837031674863180278301880710348025000000 : Int) = (332699197665594670000499977967236637251567921 : Int) * 259654837031674863180278301880710348025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P06LogArgument / pow2z q11EdgeS005G028082P06LogK) = N3.frac (332699197665594670000499977967236637251567921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259654837031674863180278301880710348025000000 : Nat) := by decide +kernel
  have hInt17 : ((1408818878812 : Int)-1) * 259654837031674863180278301880710348025000000 < (332699197665594670000499977967236637251567921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (332699197665594670000499977967236637251567921 : Int) * 1099511627776 ≤ (1408818878812 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G028082P06LogArgument / pow2z q11EdgeS005G028082P06LogK)) = N3.frac (1408818878812) 1099511627776 := root129_rup_cert (1408818878812 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082P06LogUp = N3.frac (352204719703) (274877906944) := by simp only [q11EdgeS005G028082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1408818878812 : Int) * 274877906944 = (352204719703 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G028082P06LogArgument / pow2z q11EdgeS005G028082P06LogK)) = q11EdgeS005G028082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082P06LogY_exact : logCoordinate q11EdgeS005G028082P06LogDown = q11EdgeS005G028082P06LogY := by
  have hBridge1 : q11EdgeS005G028082P06LogDown = N3.frac (1408818878811) (1099511627776) := by simp only [q11EdgeS005G028082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1408818878811 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (309307251035 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082P06LogDown - (1 : Rat)) = N3.frac (309307251035) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1408818878811 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2508330506587 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082P06LogDown + (1 : Rat)) = N3.frac (2508330506587) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (309307251035 : Int) * 1099511627776 * (2508330506587 : Int) = (309307251035 : Int) * 1099511627776 * (2508330506587 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G028082P06LogDown - (1 : Rat)) / (q11EdgeS005G028082P06LogDown + (1 : Rat))) = N3.frac (309307251035) (2508330506587) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G028082P06LogDown = ((q11EdgeS005G028082P06LogDown - (1 : Rat)) / (q11EdgeS005G028082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G028082P06LogDown = N3.frac (309307251035) (2508330506587) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G028082P06LogY = N3.frac (309307251035) (2508330506587) := by simp only [q11EdgeS005G028082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (309307251035 : Int) * 2508330506587 = (309307251035 : Int) * 2508330506587 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G028082P06LogDown = q11EdgeS005G028082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G028082P06LogH0 : Rat := ((6867469657507659312050814086405410119869288117987394935615384828620698156936541828904234715229821481675713152999300143840626332 : Rat) / 6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357)
def q11EdgeS005G028082P06LogH1 : Rat := ((365323441342304182293685368899634835963000653353805607230837752315768675668835901632870961630251356391 : Rat) / 1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853)
def q11EdgeS005G028082P06LogH2 : Rat := ((174497514437457178336878883490337728566609790485698526296943464976890135702112 : Rat) / 863001995002209133462306584845534150304966799869087707536827335493207083191185)
def q11EdgeS005G028082P06LogH3 : Rat := ((3965916363351140345830042346337524506646895474128639 : Rat) / 27432935039597002327470305033301197099655928906358373)
def q11EdgeS005G028082P06LogH4 : Rat := ((70069980012910413131415284 : Rat) / 622880471097224608988468331)
def q11EdgeS005G028082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P06LogP1 : Rat := ((95670975542828508571225 : Rat) / 6291721930274996050388569)
def q11EdgeS005G028082P06LogP2 : Rat := ((9152935561316490640272695106410493290898000625 : Rat) / 39585764847903322261861912024965652380455885867761)
def q11EdgeS005G028082P06LogP3 : Rat := ((875670274231795302931221752776224807112649916145865064545027907015625 : Rat) / 249062624820262376179597859984281140059153477595696308091436460459800024009)
def q11EdgeS005G028082P06LogP4 : Rat := ((83776229389612021593251385878930786709204267958489710294169242973117153062763017622500390625 : Rat) / 1567032778593498338688067602720959137529437968686602246233152412837111878663159381766784199979153121)
def q11EdgeS005G028082P06LogP5 : Rat := ((8014953593003962630831334520548100022183904273065791392415091627174432848112268213472919280851008388798723134765625 : Rat) / 9859334498536475877884919323928064105074767643513831221031900416569498965643243825291470132672916088234058290421871599073849)
def q11EdgeS005G028082P06LogP6 : Rat := ((766798429173187588913120973277610934754505289887814594994088266452047878445627962864150898173575484159407091249295798675832771093994140625 : Rat) / 62032191082358776232361842320739429736387493202172144149563994175129427433525025010920402680401269664519748642973998328361890762011998358676976432081)
theorem q11EdgeS005G028082P06LogH6_exact : hsum (q11EdgeS005G028082P06LogY ^ 2) 6 0 = q11EdgeS005G028082P06LogH6 := by
  have hBridge1 : q11EdgeS005G028082P06LogY = N3.frac (309307251035) (2508330506587) := by simp only [q11EdgeS005G028082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (309307251035 : Int) * (309307251035 : Int) * (6291721930274996050388569 : Int) = (95670975542828508571225 : Int) * 2508330506587 * 2508330506587 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) = N3.frac (95670975542828508571225) (6291721930274996050388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P06LogY ^ 2) = (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) := pow_two q11EdgeS005G028082P06LogY
  have hBridge8 : (q11EdgeS005G028082P06LogY ^ 2) = N3.frac (95670975542828508571225) (6291721930274996050388569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G028082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G028082P06LogH5_exact : hsum (q11EdgeS005G028082P06LogY ^ 2) 5 1 = q11EdgeS005G028082P06LogH5 := by
  have hBridge1 : q11EdgeS005G028082P06LogY = N3.frac (309307251035) (2508330506587) := by simp only [q11EdgeS005G028082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (309307251035 : Int) * (309307251035 : Int) * (6291721930274996050388569 : Int) = (95670975542828508571225 : Int) * 2508330506587 * 2508330506587 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) = N3.frac (95670975542828508571225) (6291721930274996050388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P06LogY ^ 2) = (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) := pow_two q11EdgeS005G028082P06LogY
  have hBridge8 : (q11EdgeS005G028082P06LogY ^ 2) = N3.frac (95670975542828508571225) (6291721930274996050388569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95670975542828508571225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6291721930274996050388569 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH6)) = q11EdgeS005G028082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P06LogY ^ 2) 5 0 q11EdgeS005G028082P06LogH6 q11EdgeS005G028082P06LogH5 q11EdgeS005G028082P06LogH6_exact hBridge32
theorem q11EdgeS005G028082P06LogH4_exact : hsum (q11EdgeS005G028082P06LogY ^ 2) 4 2 = q11EdgeS005G028082P06LogH4 := by
  have hBridge1 : q11EdgeS005G028082P06LogY = N3.frac (309307251035) (2508330506587) := by simp only [q11EdgeS005G028082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (309307251035 : Int) * (309307251035 : Int) * (6291721930274996050388569 : Int) = (95670975542828508571225 : Int) * 2508330506587 * 2508330506587 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) = N3.frac (95670975542828508571225) (6291721930274996050388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P06LogY ^ 2) = (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) := pow_two q11EdgeS005G028082P06LogY
  have hBridge8 : (q11EdgeS005G028082P06LogY ^ 2) = N3.frac (95670975542828508571225) (6291721930274996050388569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P06LogH4 = N3.frac (70069980012910413131415284) (622880471097224608988468331) := by simp only [q11EdgeS005G028082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (69208941233024956554274259 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95670975542828508571225 : Int) * (1 : Int) * (69208941233024956554274259 : Int) = (95670975542828508571225 : Int) * 6291721930274996050388569 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH5) = N3.frac (95670975542828508571225) (69208941233024956554274259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (69208941233024956554274259 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (622880471097224608988468331 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 69208941233024956554274259 + (95670975542828508571225 : Int) * 9) * (622880471097224608988468331 : Int) = (70069980012910413131415284 : Int) * 9 * 69208941233024956554274259 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH5)) = N3.frac (70069980012910413131415284) (622880471097224608988468331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (622880471097224608988468331 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (622880471097224608988468331 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (70069980012910413131415284 : Int) * 622880471097224608988468331 = (70069980012910413131415284 : Int) * 622880471097224608988468331 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH5)) = q11EdgeS005G028082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P06LogY ^ 2) 4 1 q11EdgeS005G028082P06LogH5 q11EdgeS005G028082P06LogH4 q11EdgeS005G028082P06LogH5_exact hBridge32
theorem q11EdgeS005G028082P06LogH3_exact : hsum (q11EdgeS005G028082P06LogY ^ 2) 3 3 = q11EdgeS005G028082P06LogH3 := by
  have hBridge1 : q11EdgeS005G028082P06LogY = N3.frac (309307251035) (2508330506587) := by simp only [q11EdgeS005G028082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (309307251035 : Int) * (309307251035 : Int) * (6291721930274996050388569 : Int) = (95670975542828508571225 : Int) * 2508330506587 * 2508330506587 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) = N3.frac (95670975542828508571225) (6291721930274996050388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P06LogY ^ 2) = (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) := pow_two q11EdgeS005G028082P06LogY
  have hBridge8 : (q11EdgeS005G028082P06LogY ^ 2) = N3.frac (95670975542828508571225) (6291721930274996050388569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P06LogH3 = N3.frac (3965916363351140345830042346337524506646895474128639) (27432935039597002327470305033301197099655928906358373) := by simp only [q11EdgeS005G028082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P06LogH4 = N3.frac (70069980012910413131415284) (622880471097224608988468331) := by simp only [q11EdgeS005G028082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (622880471097224608988468331 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3918990719942428903924329290471599585665132700908339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95670975542828508571225 : Int) * (70069980012910413131415284 : Int) * (3918990719942428903924329290471599585665132700908339 : Int) = (6703663344101634557959007980846417283108967602900 : Int) * 6291721930274996050388569 * 622880471097224608988468331 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH4) = N3.frac (6703663344101634557959007980846417283108967602900) (3918990719942428903924329290471599585665132700908339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3918990719942428903924329290471599585665132700908339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27432935039597002327470305033301197099655928906358373 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3918990719942428903924329290471599585665132700908339 + (6703663344101634557959007980846417283108967602900 : Int) * 7) * (27432935039597002327470305033301197099655928906358373 : Int) = (3965916363351140345830042346337524506646895474128639 : Int) * 7 * 3918990719942428903924329290471599585665132700908339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH4)) = N3.frac (3965916363351140345830042346337524506646895474128639) (27432935039597002327470305033301197099655928906358373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27432935039597002327470305033301197099655928906358373 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27432935039597002327470305033301197099655928906358373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3965916363351140345830042346337524506646895474128639 : Int) * 27432935039597002327470305033301197099655928906358373 = (3965916363351140345830042346337524506646895474128639 : Int) * 27432935039597002327470305033301197099655928906358373 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH4)) = q11EdgeS005G028082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P06LogY ^ 2) 3 2 q11EdgeS005G028082P06LogH4 q11EdgeS005G028082P06LogH3 q11EdgeS005G028082P06LogH4_exact hBridge32
theorem q11EdgeS005G028082P06LogH2_exact : hsum (q11EdgeS005G028082P06LogY ^ 2) 2 4 = q11EdgeS005G028082P06LogH2 := by
  have hBridge1 : q11EdgeS005G028082P06LogY = N3.frac (309307251035) (2508330506587) := by simp only [q11EdgeS005G028082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (309307251035 : Int) * (309307251035 : Int) * (6291721930274996050388569 : Int) = (95670975542828508571225 : Int) * 2508330506587 * 2508330506587 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) = N3.frac (95670975542828508571225) (6291721930274996050388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P06LogY ^ 2) = (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) := pow_two q11EdgeS005G028082P06LogY
  have hBridge8 : (q11EdgeS005G028082P06LogY ^ 2) = N3.frac (95670975542828508571225) (6291721930274996050388569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P06LogH2 = N3.frac (174497514437457178336878883490337728566609790485698526296943464976890135702112) (863001995002209133462306584845534150304966799869087707536827335493207083191185) := by simp only [q11EdgeS005G028082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P06LogH3 = N3.frac (3965916363351140345830042346337524506646895474128639) (27432935039597002327470305033301197099655928906358373) := by simp only [q11EdgeS005G028082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27432935039597002327470305033301197099655928906358373 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (172600399000441826692461316969106830060993359973817541507365467098641416638237 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95670975542828508571225 : Int) * (3965916363351140345830042346337524506646895474128639 : Int) * (172600399000441826692461316969106830060993359973817541507365467098641416638237 : Int) = (379423087403070328883513304246179701123286102376196957915599575649743812775 : Int) * 6291721930274996050388569 * 27432935039597002327470305033301197099655928906358373 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH3) = N3.frac (379423087403070328883513304246179701123286102376196957915599575649743812775) (172600399000441826692461316969106830060993359973817541507365467098641416638237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (172600399000441826692461316969106830060993359973817541507365467098641416638237 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (863001995002209133462306584845534150304966799869087707536827335493207083191185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 172600399000441826692461316969106830060993359973817541507365467098641416638237 + (379423087403070328883513304246179701123286102376196957915599575649743812775 : Int) * 5) * (863001995002209133462306584845534150304966799869087707536827335493207083191185 : Int) = (174497514437457178336878883490337728566609790485698526296943464976890135702112 : Int) * 5 * 172600399000441826692461316969106830060993359973817541507365467098641416638237 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH3)) = N3.frac (174497514437457178336878883490337728566609790485698526296943464976890135702112) (863001995002209133462306584845534150304966799869087707536827335493207083191185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (863001995002209133462306584845534150304966799869087707536827335493207083191185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (863001995002209133462306584845534150304966799869087707536827335493207083191185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (174497514437457178336878883490337728566609790485698526296943464976890135702112 : Int) * 863001995002209133462306584845534150304966799869087707536827335493207083191185 = (174497514437457178336878883490337728566609790485698526296943464976890135702112 : Int) * 863001995002209133462306584845534150304966799869087707536827335493207083191185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH3)) = q11EdgeS005G028082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P06LogY ^ 2) 2 3 q11EdgeS005G028082P06LogH3 q11EdgeS005G028082P06LogH2 q11EdgeS005G028082P06LogH3_exact hBridge32
theorem q11EdgeS005G028082P06LogH1_exact : hsum (q11EdgeS005G028082P06LogY ^ 2) 1 5 = q11EdgeS005G028082P06LogH1 := by
  have hBridge1 : q11EdgeS005G028082P06LogY = N3.frac (309307251035) (2508330506587) := by simp only [q11EdgeS005G028082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (309307251035 : Int) * (309307251035 : Int) * (6291721930274996050388569 : Int) = (95670975542828508571225 : Int) * 2508330506587 * 2508330506587 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) = N3.frac (95670975542828508571225) (6291721930274996050388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P06LogY ^ 2) = (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) := pow_two q11EdgeS005G028082P06LogY
  have hBridge8 : (q11EdgeS005G028082P06LogY ^ 2) = N3.frac (95670975542828508571225) (6291721930274996050388569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P06LogH1 = N3.frac (365323441342304182293685368899634835963000653353805607230837752315768675668835901632870961630251356391) (1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853) := by simp only [q11EdgeS005G028082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P06LogH2 = N3.frac (174497514437457178336878883490337728566609790485698526296943464976890135702112) (863001995002209133462306584845534150304966799869087707536827335493207083191185) := by simp only [q11EdgeS005G028082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (863001995002209133462306584845534150304966799869087707536827335493207083191185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95670975542828508571225 : Int) * (174497514437457178336878883490337728566609790485698526296943464976890135702112 : Int) * (1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853 : Int) = (3338869487206066056741752671093275193700482587200488350979544950395831697646084444743811435066985440 : Int) * 6291721930274996050388569 * 863001995002209133462306584845534150304966799869087707536827335493207083191185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH2) = N3.frac (3338869487206066056741752671093275193700482587200488350979544950395831697646084444743811435066985440) (1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853 + (3338869487206066056741752671093275193700482587200488350979544950395831697646084444743811435066985440 : Int) * 3) * (1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853 : Int) = (365323441342304182293685368899634835963000653353805607230837752315768675668835901632870961630251356391 : Int) * 3 * 1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH2)) = N3.frac (365323441342304182293685368899634835963000653353805607230837752315768675668835901632870961630251356391) (1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (365323441342304182293685368899634835963000653353805607230837752315768675668835901632870961630251356391 : Int) * 1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853 = (365323441342304182293685368899634835963000653353805607230837752315768675668835901632870961630251356391 : Int) * 1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH2)) = q11EdgeS005G028082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P06LogY ^ 2) 1 4 q11EdgeS005G028082P06LogH2 q11EdgeS005G028082P06LogH1 q11EdgeS005G028082P06LogH2_exact hBridge32
theorem q11EdgeS005G028082P06LogH0_exact : hsum (q11EdgeS005G028082P06LogY ^ 2) 0 6 = q11EdgeS005G028082P06LogH0 := by
  have hBridge1 : q11EdgeS005G028082P06LogY = N3.frac (309307251035) (2508330506587) := by simp only [q11EdgeS005G028082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (309307251035 : Int) * (309307251035 : Int) * (6291721930274996050388569 : Int) = (95670975542828508571225 : Int) * 2508330506587 * 2508330506587 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) = N3.frac (95670975542828508571225) (6291721930274996050388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P06LogY ^ 2) = (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) := pow_two q11EdgeS005G028082P06LogY
  have hBridge8 : (q11EdgeS005G028082P06LogY ^ 2) = N3.frac (95670975542828508571225) (6291721930274996050388569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082P06LogH0 = N3.frac (6867469657507659312050814086405410119869288117987394935615384828620698156936541828904234715229821481675713152999300143840626332) (6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357) := by simp only [q11EdgeS005G028082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082P06LogH1 = N3.frac (365323441342304182293685368899634835963000653353805607230837752315768675668835901632870961630251356391) (1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853) := by simp only [q11EdgeS005G028082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95670975542828508571225 : Int) * (365323441342304182293685368899634835963000653353805607230837752315768675668835901632870961630251356391 : Int) * (6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357 : Int) = (34950850021881528676564994923261695052474141032309899440277839938035373745773857977245913287490632529510757736943125682448975 : Int) * 6291721930274996050388569 * 1085953715565294348710830848685624682307900512299815356639574622096118531913569451564381450585553112853 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH1) = N3.frac (34950850021881528676564994923261695052474141032309899440277839938035373745773857977245913287490632529510757736943125682448975) (6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357 + (34950850021881528676564994923261695052474141032309899440277839938035373745773857977245913287490632529510757736943125682448975 : Int) * 1) * (6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357 : Int) = (6867469657507659312050814086405410119869288117987394935615384828620698156936541828904234715229821481675713152999300143840626332 : Int) * 1 * 6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH1)) = N3.frac (6867469657507659312050814086405410119869288117987394935615384828620698156936541828904234715229821481675713152999300143840626332) (6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6867469657507659312050814086405410119869288117987394935615384828620698156936541828904234715229821481675713152999300143840626332 : Int) * 6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357 = (6867469657507659312050814086405410119869288117987394935615384828620698156936541828904234715229821481675713152999300143840626332 : Int) * 6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082P06LogY ^ 2) * q11EdgeS005G028082P06LogH1)) = q11EdgeS005G028082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082P06LogY ^ 2) 0 5 q11EdgeS005G028082P06LogH1 q11EdgeS005G028082P06LogH0 q11EdgeS005G028082P06LogH1_exact hBridge32
theorem q11EdgeS005G028082P06LogP0_exact : (q11EdgeS005G028082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P06LogP0 := by
  have hBridge1 : q11EdgeS005G028082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G028082P06LogP1_exact : (q11EdgeS005G028082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P06LogP1 := by
  have hBridge1 : q11EdgeS005G028082P06LogP1 = N3.frac (95670975542828508571225) (6291721930274996050388569) := by simp only [q11EdgeS005G028082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P06LogY = N3.frac (309307251035) (2508330506587) := by simp only [q11EdgeS005G028082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (309307251035 : Int) * (309307251035 : Int) * (6291721930274996050388569 : Int) = (95670975542828508571225 : Int) * 2508330506587 * 2508330506587 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) = N3.frac (95670975542828508571225) (6291721930274996050388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P06LogY ^ 2) = (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) := pow_two q11EdgeS005G028082P06LogY
  have hBridge10 : (q11EdgeS005G028082P06LogY ^ 2) = N3.frac (95670975542828508571225) (6291721930274996050388569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (95670975542828508571225 : Int) * (6291721930274996050388569 : Int) = (95670975542828508571225 : Int) * 1 * 6291721930274996050388569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P06LogP0 * (q11EdgeS005G028082P06LogY ^ 2)) = N3.frac (95670975542828508571225) (6291721930274996050388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (95670975542828508571225 : Int) * 6291721930274996050388569 = (95670975542828508571225 : Int) * 6291721930274996050388569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P06LogP0 * (q11EdgeS005G028082P06LogY ^ 2)) = q11EdgeS005G028082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P06LogY ^ 2) 0 q11EdgeS005G028082P06LogP0 q11EdgeS005G028082P06LogP1 q11EdgeS005G028082P06LogP0_exact hBridge19
theorem q11EdgeS005G028082P06LogP2_exact : (q11EdgeS005G028082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P06LogP2 := by
  have hBridge1 : q11EdgeS005G028082P06LogP2 = N3.frac (9152935561316490640272695106410493290898000625) (39585764847903322261861912024965652380455885867761) := by simp only [q11EdgeS005G028082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P06LogP1 = N3.frac (95670975542828508571225) (6291721930274996050388569) := by simp only [q11EdgeS005G028082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P06LogY = N3.frac (309307251035) (2508330506587) := by simp only [q11EdgeS005G028082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (309307251035 : Int) * (309307251035 : Int) * (6291721930274996050388569 : Int) = (95670975542828508571225 : Int) * 2508330506587 * 2508330506587 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) = N3.frac (95670975542828508571225) (6291721930274996050388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P06LogY ^ 2) = (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) := pow_two q11EdgeS005G028082P06LogY
  have hBridge10 : (q11EdgeS005G028082P06LogY ^ 2) = N3.frac (95670975542828508571225) (6291721930274996050388569) := hBridge9.trans hBridge8
  have hInt11 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (39585764847903322261861912024965652380455885867761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (95670975542828508571225 : Int) * (95670975542828508571225 : Int) * (39585764847903322261861912024965652380455885867761 : Int) = (9152935561316490640272695106410493290898000625 : Int) * 6291721930274996050388569 * 6291721930274996050388569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P06LogP1 * (q11EdgeS005G028082P06LogY ^ 2)) = N3.frac (9152935561316490640272695106410493290898000625) (39585764847903322261861912024965652380455885867761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39585764847903322261861912024965652380455885867761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (39585764847903322261861912024965652380455885867761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9152935561316490640272695106410493290898000625 : Int) * 39585764847903322261861912024965652380455885867761 = (9152935561316490640272695106410493290898000625 : Int) * 39585764847903322261861912024965652380455885867761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P06LogP1 * (q11EdgeS005G028082P06LogY ^ 2)) = q11EdgeS005G028082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P06LogY ^ 2) 1 q11EdgeS005G028082P06LogP1 q11EdgeS005G028082P06LogP2 q11EdgeS005G028082P06LogP1_exact hBridge19
theorem q11EdgeS005G028082P06LogP3_exact : (q11EdgeS005G028082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P06LogP3 := by
  have hBridge1 : q11EdgeS005G028082P06LogP3 = N3.frac (875670274231795302931221752776224807112649916145865064545027907015625) (249062624820262376179597859984281140059153477595696308091436460459800024009) := by simp only [q11EdgeS005G028082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P06LogP2 = N3.frac (9152935561316490640272695106410493290898000625) (39585764847903322261861912024965652380455885867761) := by simp only [q11EdgeS005G028082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P06LogY = N3.frac (309307251035) (2508330506587) := by simp only [q11EdgeS005G028082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (309307251035 : Int) * (309307251035 : Int) * (6291721930274996050388569 : Int) = (95670975542828508571225 : Int) * 2508330506587 * 2508330506587 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) = N3.frac (95670975542828508571225) (6291721930274996050388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P06LogY ^ 2) = (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) := pow_two q11EdgeS005G028082P06LogY
  have hBridge10 : (q11EdgeS005G028082P06LogY ^ 2) = N3.frac (95670975542828508571225) (6291721930274996050388569) := hBridge9.trans hBridge8
  have hInt11 : (39585764847903322261861912024965652380455885867761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (249062624820262376179597859984281140059153477595696308091436460459800024009 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9152935561316490640272695106410493290898000625 : Int) * (95670975542828508571225 : Int) * (249062624820262376179597859984281140059153477595696308091436460459800024009 : Int) = (875670274231795302931221752776224807112649916145865064545027907015625 : Int) * 39585764847903322261861912024965652380455885867761 * 6291721930274996050388569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P06LogP2 * (q11EdgeS005G028082P06LogY ^ 2)) = N3.frac (875670274231795302931221752776224807112649916145865064545027907015625) (249062624820262376179597859984281140059153477595696308091436460459800024009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (249062624820262376179597859984281140059153477595696308091436460459800024009 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (249062624820262376179597859984281140059153477595696308091436460459800024009 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (875670274231795302931221752776224807112649916145865064545027907015625 : Int) * 249062624820262376179597859984281140059153477595696308091436460459800024009 = (875670274231795302931221752776224807112649916145865064545027907015625 : Int) * 249062624820262376179597859984281140059153477595696308091436460459800024009 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P06LogP2 * (q11EdgeS005G028082P06LogY ^ 2)) = q11EdgeS005G028082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P06LogY ^ 2) 2 q11EdgeS005G028082P06LogP2 q11EdgeS005G028082P06LogP3 q11EdgeS005G028082P06LogP2_exact hBridge19
theorem q11EdgeS005G028082P06LogP4_exact : (q11EdgeS005G028082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P06LogP4 := by
  have hBridge1 : q11EdgeS005G028082P06LogP4 = N3.frac (83776229389612021593251385878930786709204267958489710294169242973117153062763017622500390625) (1567032778593498338688067602720959137529437968686602246233152412837111878663159381766784199979153121) := by simp only [q11EdgeS005G028082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P06LogP3 = N3.frac (875670274231795302931221752776224807112649916145865064545027907015625) (249062624820262376179597859984281140059153477595696308091436460459800024009) := by simp only [q11EdgeS005G028082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P06LogY = N3.frac (309307251035) (2508330506587) := by simp only [q11EdgeS005G028082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (309307251035 : Int) * (309307251035 : Int) * (6291721930274996050388569 : Int) = (95670975542828508571225 : Int) * 2508330506587 * 2508330506587 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) = N3.frac (95670975542828508571225) (6291721930274996050388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P06LogY ^ 2) = (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) := pow_two q11EdgeS005G028082P06LogY
  have hBridge10 : (q11EdgeS005G028082P06LogY ^ 2) = N3.frac (95670975542828508571225) (6291721930274996050388569) := hBridge9.trans hBridge8
  have hInt11 : (249062624820262376179597859984281140059153477595696308091436460459800024009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1567032778593498338688067602720959137529437968686602246233152412837111878663159381766784199979153121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (875670274231795302931221752776224807112649916145865064545027907015625 : Int) * (95670975542828508571225 : Int) * (1567032778593498338688067602720959137529437968686602246233152412837111878663159381766784199979153121 : Int) = (83776229389612021593251385878930786709204267958489710294169242973117153062763017622500390625 : Int) * 249062624820262376179597859984281140059153477595696308091436460459800024009 * 6291721930274996050388569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P06LogP3 * (q11EdgeS005G028082P06LogY ^ 2)) = N3.frac (83776229389612021593251385878930786709204267958489710294169242973117153062763017622500390625) (1567032778593498338688067602720959137529437968686602246233152412837111878663159381766784199979153121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1567032778593498338688067602720959137529437968686602246233152412837111878663159381766784199979153121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1567032778593498338688067602720959137529437968686602246233152412837111878663159381766784199979153121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (83776229389612021593251385878930786709204267958489710294169242973117153062763017622500390625 : Int) * 1567032778593498338688067602720959137529437968686602246233152412837111878663159381766784199979153121 = (83776229389612021593251385878930786709204267958489710294169242973117153062763017622500390625 : Int) * 1567032778593498338688067602720959137529437968686602246233152412837111878663159381766784199979153121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P06LogP3 * (q11EdgeS005G028082P06LogY ^ 2)) = q11EdgeS005G028082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P06LogY ^ 2) 3 q11EdgeS005G028082P06LogP3 q11EdgeS005G028082P06LogP4 q11EdgeS005G028082P06LogP3_exact hBridge19
theorem q11EdgeS005G028082P06LogP5_exact : (q11EdgeS005G028082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P06LogP5 := by
  have hBridge1 : q11EdgeS005G028082P06LogP5 = N3.frac (8014953593003962630831334520548100022183904273065791392415091627174432848112268213472919280851008388798723134765625) (9859334498536475877884919323928064105074767643513831221031900416569498965643243825291470132672916088234058290421871599073849) := by simp only [q11EdgeS005G028082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P06LogP4 = N3.frac (83776229389612021593251385878930786709204267958489710294169242973117153062763017622500390625) (1567032778593498338688067602720959137529437968686602246233152412837111878663159381766784199979153121) := by simp only [q11EdgeS005G028082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P06LogY = N3.frac (309307251035) (2508330506587) := by simp only [q11EdgeS005G028082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (309307251035 : Int) * (309307251035 : Int) * (6291721930274996050388569 : Int) = (95670975542828508571225 : Int) * 2508330506587 * 2508330506587 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) = N3.frac (95670975542828508571225) (6291721930274996050388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P06LogY ^ 2) = (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) := pow_two q11EdgeS005G028082P06LogY
  have hBridge10 : (q11EdgeS005G028082P06LogY ^ 2) = N3.frac (95670975542828508571225) (6291721930274996050388569) := hBridge9.trans hBridge8
  have hInt11 : (1567032778593498338688067602720959137529437968686602246233152412837111878663159381766784199979153121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9859334498536475877884919323928064105074767643513831221031900416569498965643243825291470132672916088234058290421871599073849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (83776229389612021593251385878930786709204267958489710294169242973117153062763017622500390625 : Int) * (95670975542828508571225 : Int) * (9859334498536475877884919323928064105074767643513831221031900416569498965643243825291470132672916088234058290421871599073849 : Int) = (8014953593003962630831334520548100022183904273065791392415091627174432848112268213472919280851008388798723134765625 : Int) * 1567032778593498338688067602720959137529437968686602246233152412837111878663159381766784199979153121 * 6291721930274996050388569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P06LogP4 * (q11EdgeS005G028082P06LogY ^ 2)) = N3.frac (8014953593003962630831334520548100022183904273065791392415091627174432848112268213472919280851008388798723134765625) (9859334498536475877884919323928064105074767643513831221031900416569498965643243825291470132672916088234058290421871599073849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9859334498536475877884919323928064105074767643513831221031900416569498965643243825291470132672916088234058290421871599073849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9859334498536475877884919323928064105074767643513831221031900416569498965643243825291470132672916088234058290421871599073849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8014953593003962630831334520548100022183904273065791392415091627174432848112268213472919280851008388798723134765625 : Int) * 9859334498536475877884919323928064105074767643513831221031900416569498965643243825291470132672916088234058290421871599073849 = (8014953593003962630831334520548100022183904273065791392415091627174432848112268213472919280851008388798723134765625 : Int) * 9859334498536475877884919323928064105074767643513831221031900416569498965643243825291470132672916088234058290421871599073849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P06LogP4 * (q11EdgeS005G028082P06LogY ^ 2)) = q11EdgeS005G028082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P06LogY ^ 2) 4 q11EdgeS005G028082P06LogP4 q11EdgeS005G028082P06LogP5 q11EdgeS005G028082P06LogP4_exact hBridge19
theorem q11EdgeS005G028082P06LogP6_exact : (q11EdgeS005G028082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P06LogP6 := by
  have hBridge1 : q11EdgeS005G028082P06LogP6 = N3.frac (766798429173187588913120973277610934754505289887814594994088266452047878445627962864150898173575484159407091249295798675832771093994140625) (62032191082358776232361842320739429736387493202172144149563994175129427433525025010920402680401269664519748642973998328361890762011998358676976432081) := by simp only [q11EdgeS005G028082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082P06LogP5 = N3.frac (8014953593003962630831334520548100022183904273065791392415091627174432848112268213472919280851008388798723134765625) (9859334498536475877884919323928064105074767643513831221031900416569498965643243825291470132672916088234058290421871599073849) := by simp only [q11EdgeS005G028082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P06LogY = N3.frac (309307251035) (2508330506587) := by simp only [q11EdgeS005G028082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (309307251035 : Int) * (309307251035 : Int) * (6291721930274996050388569 : Int) = (95670975542828508571225 : Int) * 2508330506587 * 2508330506587 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) = N3.frac (95670975542828508571225) (6291721930274996050388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P06LogY ^ 2) = (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) := pow_two q11EdgeS005G028082P06LogY
  have hBridge10 : (q11EdgeS005G028082P06LogY ^ 2) = N3.frac (95670975542828508571225) (6291721930274996050388569) := hBridge9.trans hBridge8
  have hInt11 : (9859334498536475877884919323928064105074767643513831221031900416569498965643243825291470132672916088234058290421871599073849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (62032191082358776232361842320739429736387493202172144149563994175129427433525025010920402680401269664519748642973998328361890762011998358676976432081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8014953593003962630831334520548100022183904273065791392415091627174432848112268213472919280851008388798723134765625 : Int) * (95670975542828508571225 : Int) * (62032191082358776232361842320739429736387493202172144149563994175129427433525025010920402680401269664519748642973998328361890762011998358676976432081 : Int) = (766798429173187588913120973277610934754505289887814594994088266452047878445627962864150898173575484159407091249295798675832771093994140625 : Int) * 9859334498536475877884919323928064105074767643513831221031900416569498965643243825291470132672916088234058290421871599073849 * 6291721930274996050388569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082P06LogP5 * (q11EdgeS005G028082P06LogY ^ 2)) = N3.frac (766798429173187588913120973277610934754505289887814594994088266452047878445627962864150898173575484159407091249295798675832771093994140625) (62032191082358776232361842320739429736387493202172144149563994175129427433525025010920402680401269664519748642973998328361890762011998358676976432081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62032191082358776232361842320739429736387493202172144149563994175129427433525025010920402680401269664519748642973998328361890762011998358676976432081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (62032191082358776232361842320739429736387493202172144149563994175129427433525025010920402680401269664519748642973998328361890762011998358676976432081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (766798429173187588913120973277610934754505289887814594994088266452047878445627962864150898173575484159407091249295798675832771093994140625 : Int) * 62032191082358776232361842320739429736387493202172144149563994175129427433525025010920402680401269664519748642973998328361890762011998358676976432081 = (766798429173187588913120973277610934754505289887814594994088266452047878445627962864150898173575484159407091249295798675832771093994140625 : Int) * 62032191082358776232361842320739429736387493202172144149563994175129427433525025010920402680401269664519748642973998328361890762011998358676976432081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082P06LogP5 * (q11EdgeS005G028082P06LogY ^ 2)) = q11EdgeS005G028082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P06LogY ^ 2) 5 q11EdgeS005G028082P06LogP5 q11EdgeS005G028082P06LogP6 q11EdgeS005G028082P06LogP5_exact hBridge19
def q11EdgeS005G028082P06LogPositive : QI := ⟨((68138267267 : Rat) / 274877906944), ((272553069077 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P06LogPositive_exact : logPos q11EdgeS005G028082P06LogArgument q11EdgeS005G028082P06LogK = q11EdgeS005G028082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G028082P06LogArgument q11EdgeS005G028082P06LogK q11EdgeS005G028082P06LogDown q11EdgeS005G028082P06LogUp q11EdgeS005G028082P06LogY q11EdgeS005G028082P06LogH0 q11EdgeS005G028082P06LogP6 q11EdgeS005G028082P06LogPositive
    q11EdgeS005G028082P06LogDown_exact q11EdgeS005G028082P06LogUp_exact q11EdgeS005G028082P06LogY_exact q11EdgeS005G028082P06LogH0_exact q11EdgeS005G028082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P06LogDown = N3.frac (1408818878811) (1099511627776) := by simp only [q11EdgeS005G028082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P06LogUp = N3.frac (352204719703) (274877906944) := by simp only [q11EdgeS005G028082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P06LogY = N3.frac (309307251035) (2508330506587) := by simp only [q11EdgeS005G028082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G028082P06LogH0 = N3.frac (6867469657507659312050814086405410119869288117987394935615384828620698156936541828904234715229821481675713152999300143840626332) (6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357) := by simp only [q11EdgeS005G028082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P06LogP6 = N3.frac (766798429173187588913120973277610934754505289887814594994088266452047878445627962864150898173575484159407091249295798675832771093994140625) (62032191082358776232361842320739429736387493202172144149563994175129427433525025010920402680401269664519748642973998328361890762011998358676976432081) := by simp only [q11EdgeS005G028082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1408818878811 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G028082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2508330506587 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2508330506587 ≤ (309307251035 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G028082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (17138215361646006115168840169848141865087883085491090592534769333761307614744990372776867909566482948398451730535660788128355767580402750559 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (309307251035 : Int) * (6867469657507659312050814086405410119869288117987394935615384828620698156936541828904234715229821481675713152999300143840626332 : Int) * (17138215361646006115168840169848141865087883085491090592534769333761307614744990372776867909566482948398451730535660788128355767580402750559 : Int) = (2124158161329967051267756553299912368728539341297069864316075497394312737624532770037660146038152130750905460677405892770224217903555253620 : Int) * 2508330506587 * 6832518807485777783374249091482148424816813976955085036175106988682662783190767970926988801942330849146202395262357018158177357 := by decide +kernel
  have hBridge21 : (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogH0) = N3.frac (2124158161329967051267756553299912368728539341297069864316075497394312737624532770037660146038152130750905460677405892770224217903555253620) (17138215361646006115168840169848141865087883085491090592534769333761307614744990372776867909566482948398451730535660788128355767580402750559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (17138215361646006115168840169848141865087883085491090592534769333761307614744990372776867909566482948398451730535660788128355767580402750559 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (17138215361646006115168840169848141865087883085491090592534769333761307614744990372776867909566482948398451730535660788128355767580402750559 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2124158161329967051267756553299912368728539341297069864316075497394312737624532770037660146038152130750905460677405892770224217903555253620 : Int) * (17138215361646006115168840169848141865087883085491090592534769333761307614744990372776867909566482948398451730535660788128355767580402750559 : Int) = (4248316322659934102535513106599824737457078682594139728632150994788625475249065540075320292076304261501810921354811785540448435807110507240 : Int) * 1 * 17138215361646006115168840169848141865087883085491090592534769333761307614744990372776867909566482948398451730535660788128355767580402750559 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogH0)) = N3.frac (4248316322659934102535513106599824737457078682594139728632150994788625475249065540075320292076304261501810921354811785540448435807110507240) (17138215361646006115168840169848141865087883085491090592534769333761307614744990372776867909566482948398451730535660788128355767580402750559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (62032191082358776232361842320739429736387493202172144149563994175129427433525025010920402680401269664519748642973998328361890762011998358676976432081 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (155597237282314573025805555171868949527098332691135473143455841804477513910625081252783818862464949394042816653696875025248872624942711298392432820975194528617547 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (309307251035 : Int) * (766798429173187588913120973277610934754505289887814594994088266452047878445627962864150898173575484159407091249295798675832771093994140625 : Int) * (155597237282314573025805555171868949527098332691135473143455841804477513910625081252783818862464949394042816653696875025248872624942711298392432820975194528617547 : Int) = (237176314225514801055097091686901532141172773796565715921373313772431541928221013907837579463494835282415395129805087367996627516449737235115966796875 : Int) * 2508330506587 * 62032191082358776232361842320739429736387493202172144149563994175129427433525025010920402680401269664519748642973998328361890762011998358676976432081 := by decide +kernel
  have hBridge31 : (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogP6) = N3.frac (237176314225514801055097091686901532141172773796565715921373313772431541928221013907837579463494835282415395129805087367996627516449737235115966796875) (155597237282314573025805555171868949527098332691135473143455841804477513910625081252783818862464949394042816653696875025248872624942711298392432820975194528617547) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2508330506587 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (309307251035 : Int) * (309307251035 : Int) * (6291721930274996050388569 : Int) = (95670975542828508571225 : Int) * 2508330506587 * 2508330506587 := by decide +kernel
  have hBridge36 : (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) = N3.frac (95670975542828508571225) (6291721930274996050388569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G028082P06LogY ^ 2) = (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogY) := pow_two q11EdgeS005G028082P06LogY
  have hBridge38 : (q11EdgeS005G028082P06LogY ^ 2) = N3.frac (95670975542828508571225) (6291721930274996050388569) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6291721930274996050388569 - (95670975542828508571225 : Int) * 1) * (6291721930274996050388569 : Int) = (6196050954732167541817344 : Int) * 1 * 6291721930274996050388569 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G028082P06LogY ^ 2)) = N3.frac (6196050954732167541817344) (6291721930274996050388569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (155597237282314573025805555171868949527098332691135473143455841804477513910625081252783818862464949394042816653696875025248872624942711298392432820975194528617547 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6291721930274996050388569 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (153231249139873356728216919930482578885254565884938591914218438813555179544004510028183470699238433663961036274361419463250164691868623521269566813058666827087872 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6196050954732167541817344 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (237176314225514801055097091686901532141172773796565715921373313772431541928221013907837579463494835282415395129805087367996627516449737235115966796875 : Int) * 6291721930274996050388569 * (153231249139873356728216919930482578885254565884938591914218438813555179544004510028183470699238433663961036274361419463250164691868623521269566813058666827087872 : Int) = (237176314225514801055097091686901532141172773796565715921373313772431541928221013907837579463494835282415395129805087367996627516449737235115966796875 : Int) * 155597237282314573025805555171868949527098332691135473143455841804477513910625081252783818862464949394042816653696875025248872624942711298392432820975194528617547 * (6196050954732167541817344 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogP6) / ((1 : Rat) - (q11EdgeS005G028082P06LogY ^ 2))) = N3.frac (237176314225514801055097091686901532141172773796565715921373313772431541928221013907837579463494835282415395129805087367996627516449737235115966796875) (153231249139873356728216919930482578885254565884938591914218438813555179544004510028183470699238433663961036274361419463250164691868623521269566813058666827087872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (153231249139873356728216919930482578885254565884938591914218438813555179544004510028183470699238433663961036274361419463250164691868623521269566813058666827087872 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (76615624569936678364108459965241289442627282942469295957109219406777589772002255014091735349619216831980518137180709731625082345934311760634783406529333413543936 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (237176314225514801055097091686901532141172773796565715921373313772431541928221013907837579463494835282415395129805087367996627516449737235115966796875 : Int) * (76615624569936678364108459965241289442627282942469295957109219406777589772002255014091735349619216831980518137180709731625082345934311760634783406529333413543936 : Int) = (237176314225514801055097091686901532141172773796565715921373313772431541928221013907837579463494835282415395129805087367996627516449737235115966796875 : Int) * 1 * 153231249139873356728216919930482578885254565884938591914218438813555179544004510028183470699238433663961036274361419463250164691868623521269566813058666827087872 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogP6) / ((1 : Rat) - (q11EdgeS005G028082P06LogY ^ 2)))) = N3.frac (237176314225514801055097091686901532141172773796565715921373313772431541928221013907837579463494835282415395129805087367996627516449737235115966796875) (76615624569936678364108459965241289442627282942469295957109219406777589772002255014091735349619216831980518137180709731625082345934311760634783406529333413543936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G028082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G028082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G028082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G028082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((352204719703 : Int) * 1099511627776 - (1408818878811 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G028082P06LogUp - q11EdgeS005G028082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1408818878811 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1408818878811 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1408818878811 : Int) = (1 : Int) * 1099511627776 * (1408818878811 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G028082P06LogUp - q11EdgeS005G028082P06LogDown) / q11EdgeS005G028082P06LogDown) = N3.frac (1) (1408818878811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (17138215361646006115168840169848141865087883085491090592534769333761307614744990372776867909566482948398451730535660788128355767580402750559 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (76615624569936678364108459965241289442627282942469295957109219406777589772002255014091735349619216831980518137180709731625082345934311760634783406529333413543936 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((4248316322659934102535513106599824737457078682594139728632150994788625475249065540075320292076304261501810921354811785540448435807110507240 : Int) * 76615624569936678364108459965241289442627282942469295957109219406777589772002255014091735349619216831980518137180709731625082345934311760634783406529333413543936 - (237176314225514801055097091686901532141172773796565715921373313772431541928221013907837579463494835282415395129805087367996627516449737235115966796875 : Int) * 17138215361646006115168840169848141865087883085491090592534769333761307614744990372776867909566482948398451730535660788128355767580402750559) * (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 : Int) = (1462376911482922747827786593126034048178385408636025791011616083829684573396183020097071010098079845164466069700282749904814564689956014664054850437201649849394545 : Int) * 17138215361646006115168840169848141865087883085491090592534769333761307614744990372776867909566482948398451730535660788128355767580402750559 * 76615624569936678364108459965241289442627282942469295957109219406777589772002255014091735349619216831980518137180709731625082345934311760634783406529333413543936 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogP6) / ((1 : Rat) - (q11EdgeS005G028082P06LogY ^ 2))))) = N3.frac (1462376911482922747827786593126034048178385408636025791011616083829684573396183020097071010098079845164466069700282749904814564689956014664054850437201649849394545) (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G028082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1462376911482922747827786593126034048178385408636025791011616083829684573396183020097071010098079845164466069700282749904814564689956014664054850437201649849394545 : Int) * 1 + (0 : Int) * 5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072) * (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 : Int) = (1462376911482922747827786593126034048178385408636025791011616083829684573396183020097071010098079845164466069700282749904814564689956014664054850437201649849394545 : Int) * 5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogP6) / ((1 : Rat) - (q11EdgeS005G028082P06LogY ^ 2))))) + ((q11EdgeS005G028082P06LogK : Rat) * L2.lo)) = N3.frac (1462376911482922747827786593126034048178385408636025791011616083829684573396183020097071010098079845164466069700282749904814564689956014664054850437201649849394545) (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (17138215361646006115168840169848141865087883085491090592534769333761307614744990372776867909566482948398451730535660788128355767580402750559 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (76615624569936678364108459965241289442627282942469295957109219406777589772002255014091735349619216831980518137180709731625082345934311760634783406529333413543936 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((4248316322659934102535513106599824737457078682594139728632150994788625475249065540075320292076304261501810921354811785540448435807110507240 : Int) * 76615624569936678364108459965241289442627282942469295957109219406777589772002255014091735349619216831980518137180709731625082345934311760634783406529333413543936 + (237176314225514801055097091686901532141172773796565715921373313772431541928221013907837579463494835282415395129805087367996627516449737235115966796875 : Int) * 17138215361646006115168840169848141865087883085491090592534769333761307614744990372776867909566482948398451730535660788128355767580402750559) * (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 : Int) = (1462376911519447900218515872488519000298168244585766398176287204081576063717137477554017046239886832401844274333774720754804548144627495301588109971409508736113295 : Int) * 17138215361646006115168840169848141865087883085491090592534769333761307614744990372776867909566482948398451730535660788128355767580402750559 * 76615624569936678364108459965241289442627282942469295957109219406777589772002255014091735349619216831980518137180709731625082345934311760634783406529333413543936 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogP6) / ((1 : Rat) - (q11EdgeS005G028082P06LogY ^ 2))))) = N3.frac (1462376911519447900218515872488519000298168244585766398176287204081576063717137477554017046239886832401844274333774720754804548144627495301588109971409508736113295) (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1408818878811 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1462376911519447900218515872488519000298168244585766398176287204081576063717137477554017046239886832401844274333774720754804548144627495301588109971409508736113295 : Int) * 1408818878811 + (1 : Int) * 5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072) * (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 : Int) = (1462376911523635381789506772200158676204884623869502342824425489945074593624702051413602496965200908640174581451349149526911087815198780525240280317459462910319247 : Int) * 5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 * 1408818878811 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogP6) / ((1 : Rat) - (q11EdgeS005G028082P06LogY ^ 2))))) + ((q11EdgeS005G028082P06LogUp - q11EdgeS005G028082P06LogDown) / q11EdgeS005G028082P06LogDown)) = N3.frac (1462376911523635381789506772200158676204884623869502342824425489945074593624702051413602496965200908640174581451349149526911087815198780525240280317459462910319247) (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G028082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1462376911523635381789506772200158676204884623869502342824425489945074593624702051413602496965200908640174581451349149526911087815198780525240280317459462910319247 : Int) * 1 + (0 : Int) * 5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072) * (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 : Int) = (1462376911523635381789506772200158676204884623869502342824425489945074593624702051413602496965200908640174581451349149526911087815198780525240280317459462910319247 : Int) * 5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogP6) / ((1 : Rat) - (q11EdgeS005G028082P06LogY ^ 2))))) + ((q11EdgeS005G028082P06LogUp - q11EdgeS005G028082P06LogDown) / q11EdgeS005G028082P06LogDown)) + ((q11EdgeS005G028082P06LogK : Rat) * L2.hi)) = N3.frac (1462376911523635381789506772200158676204884623869502342824425489945074593624702051413602496965200908640174581451349149526911087815198780525240280317459462910319247) (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 : Nat) := by decide +kernel
  have hInt113 : (272553069068 : Int) * 5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 ≤ (1462376911482922747827786593126034048178385408636025791011616083829684573396183020097071010098079845164466069700282749904814564689956014664054850437201649849394545 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1462376911482922747827786593126034048178385408636025791011616083829684573396183020097071010098079845164466069700282749904814564689956014664054850437201649849394545 : Int) * 1099511627776 < ((272553069068 : Int)+1) * 5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogP6) / ((1 : Rat) - (q11EdgeS005G028082P06LogY ^ 2))))) + ((q11EdgeS005G028082P06LogK : Rat) * L2.lo))) = N3.frac (272553069068) 1099511627776 := root129_rdn_cert (272553069068 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 : Nat) := by decide +kernel
  have hInt117 : ((272553069077 : Int)-1) * 5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 < (1462376911523635381789506772200158676204884623869502342824425489945074593624702051413602496965200908640174581451349149526911087815198780525240280317459462910319247 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1462376911523635381789506772200158676204884623869502342824425489945074593624702051413602496965200908640174581451349149526911087815198780525240280317459462910319247 : Int) * 1099511627776 ≤ (272553069077 : Int) * 5899403091885124234036351417323579287082300786570135788697409894321874412444173636085063621920679696062499896562914649335131340636942005568878322302758672842883072 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogP6) / ((1 : Rat) - (q11EdgeS005G028082P06LogY ^ 2))))) + ((q11EdgeS005G028082P06LogUp - q11EdgeS005G028082P06LogDown) / q11EdgeS005G028082P06LogDown)) + ((q11EdgeS005G028082P06LogK : Rat) * L2.hi))) = N3.frac (272553069077) 1099511627776 := root129_rup_cert (272553069077 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G028082P06LogPositive.lo = N3.frac (68138267267) (274877906944) := by simp only [q11EdgeS005G028082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G028082P06LogPositive.hi = N3.frac (272553069077) (1099511627776) := by simp only [q11EdgeS005G028082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (272553069068 : Int) * 274877906944 = (68138267267 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogP6) / ((1 : Rat) - (q11EdgeS005G028082P06LogY ^ 2))))) + ((q11EdgeS005G028082P06LogK : Rat) * L2.lo))) = q11EdgeS005G028082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (272553069077 : Int) * 1099511627776 = (272553069077 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G028082P06LogY * q11EdgeS005G028082P06LogP6) / ((1 : Rat) - (q11EdgeS005G028082P06LogY ^ 2))))) + ((q11EdgeS005G028082P06LogUp - q11EdgeS005G028082P06LogDown) / q11EdgeS005G028082P06LogDown)) + ((q11EdgeS005G028082P06LogK : Rat) * L2.hi))) = q11EdgeS005G028082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G028082P06LogValue : QI := ⟨((68138267267 : Rat) / 274877906944), ((272553069077 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G028082P06LogValue_exact : logI q11EdgeS005G028082P06LogArgument = q11EdgeS005G028082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G028082P06LogArgument q11EdgeS005G028082P06LogK q11EdgeS005G028082P06LogPositive q11EdgeS005G028082P06LogValue q11EdgeS005G028082P06LogK_exact q11EdgeS005G028082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P06LogArgument = N3.frac (332699197665594670000499977967236637251567921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (259654837031674863180278301880710348025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 259654837031674863180278301880710348025000000 < (332699197665594670000499977967236637251567921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G028082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P06LogPositive.lo = N3.frac (68138267267) (274877906944) := by simp only [q11EdgeS005G028082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G028082P06LogPositive.hi = N3.frac (272553069077) (1099511627776) := by simp only [q11EdgeS005G028082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G028082P06LogValue.lo = N3.frac (68138267267) (274877906944) := by simp only [q11EdgeS005G028082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G028082P06LogValue.hi = N3.frac (272553069077) (1099511627776) := by simp only [q11EdgeS005G028082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68138267267 : Int) * 274877906944 = (68138267267 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082P06LogPositive.lo = q11EdgeS005G028082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (272553069077 : Int) * 1099511627776 = (272553069077 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G028082P06LogPositive.hi = q11EdgeS005G028082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G028082P06AtanMagnitude : Rat := ((15338352988426983979911 : Rat) / 9870872568725000000000)
def q11EdgeS005G028082P06AtanReduced : Rat := ((9870872568725000000000 : Rat) / 15338352988426983979911)
def q11EdgeS005G028082P06AtanRatio : Rat := ((-6531568690380951939733 : Rat) / 90966029659882935919644)
def q11EdgeS005G028082P06AtanDown : Rat := ((-19736861523 : Rat) / 274877906944)
def q11EdgeS005G028082P06AtanUp : Rat := ((-78947446091 : Rat) / 1099511627776)
def q11EdgeS005G028082P06AtanIndex : Nat := 3
theorem q11EdgeS005G028082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G028082P06AtanArgument = q11EdgeS005G028082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G028082P06AtanArgument = N3.frac (-15338352988426983979911) (9870872568725000000000) := by simp only [q11EdgeS005G028082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-15338352988426983979911 : Int) * 1 < (0 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G028082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G028082P06AtanArgument) = N3.frac (15338352988426983979911) (9870872568725000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-15338352988426983979911) (9870872568725000000000))
  have hBridge8 : q11EdgeS005G028082P06AtanMagnitude = N3.frac (15338352988426983979911) (9870872568725000000000) := by simp only [q11EdgeS005G028082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (15338352988426983979911 : Int) * 9870872568725000000000 = (15338352988426983979911 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G028082P06AtanArgument) = q11EdgeS005G028082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G028082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082P06AtanMagnitude = q11EdgeS005G028082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G028082P06AtanMagnitude = N3.frac (15338352988426983979911) (9870872568725000000000) := by simp only [q11EdgeS005G028082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9870872568725000000000 < (15338352988426983979911 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G028082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (15338352988426983979911 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (15338352988426983979911 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9870872568725000000000 * (15338352988426983979911 : Int) = (9870872568725000000000 : Int) * 1 * (15338352988426983979911 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G028082P06AtanMagnitude) = N3.frac (9870872568725000000000) (15338352988426983979911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G028082P06AtanReduced = N3.frac (9870872568725000000000) (15338352988426983979911) := by simp only [q11EdgeS005G028082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (15338352988426983979911 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (15338352988426983979911 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9870872568725000000000 : Int) * 15338352988426983979911 = (9870872568725000000000 : Int) * 15338352988426983979911 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G028082P06AtanMagnitude) = q11EdgeS005G028082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G028082P06AtanIndex_exact : atIdx q11EdgeS005G028082P06AtanReduced = q11EdgeS005G028082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G028082P06AtanReduced = N3.frac (9870872568725000000000) (15338352988426983979911) := by simp only [q11EdgeS005G028082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (15338352988426983979911 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 15338352988426983979911 ≤ (9870872568725000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (15338352988426983979911 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 15338352988426983979911 ≤ (9870872568725000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (15338352988426983979911 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 15338352988426983979911 ≤ (9870872568725000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G028082P06AtanIndex]
theorem q11EdgeS005G028082P06AtanRatio_exact : (q11EdgeS005G028082P06AtanReduced - (q11EdgeS005G028082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082P06AtanReduced * ((q11EdgeS005G028082P06AtanIndex : Rat) / 4)) = q11EdgeS005G028082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G028082P06AtanReduced = N3.frac (9870872568725000000000) (15338352988426983979911) := by simp only [q11EdgeS005G028082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G028082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G028082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G028082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G028082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15338352988426983979911 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61353411953707935919644 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9870872568725000000000 : Int) * 4 - (3 : Int) * 15338352988426983979911) * (61353411953707935919644 : Int) = (-6531568690380951939733 : Int) * 15338352988426983979911 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082P06AtanReduced - ((q11EdgeS005G028082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6531568690380951939733) (61353411953707935919644) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15338352988426983979911 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5112784329475661326637 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9870872568725000000000 : Int) * (3 : Int) * (5112784329475661326637 : Int) = (2467718142181250000000 : Int) * 15338352988426983979911 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082P06AtanReduced * ((q11EdgeS005G028082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (2467718142181250000000) (5112784329475661326637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5112784329475661326637 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5112784329475661326637 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 5112784329475661326637 + (2467718142181250000000 : Int) * 1) * (5112784329475661326637 : Int) = (7580502471656911326637 : Int) * 1 * 5112784329475661326637 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G028082P06AtanReduced * ((q11EdgeS005G028082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7580502471656911326637) (5112784329475661326637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (61353411953707935919644 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5112784329475661326637 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (90966029659882935919644 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7580502471656911326637 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-6531568690380951939733 : Int) * 5112784329475661326637 * (90966029659882935919644 : Int) = (-6531568690380951939733 : Int) * 61353411953707935919644 * (7580502471656911326637 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G028082P06AtanReduced - ((q11EdgeS005G028082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P06AtanReduced * ((q11EdgeS005G028082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6531568690380951939733) (90966029659882935919644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G028082P06AtanRatio = N3.frac (-6531568690380951939733) (90966029659882935919644) := by simp only [q11EdgeS005G028082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (90966029659882935919644 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (90966029659882935919644 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-6531568690380951939733 : Int) * 90966029659882935919644 = (-6531568690380951939733 : Int) * 90966029659882935919644 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082P06AtanReduced - ((q11EdgeS005G028082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082P06AtanReduced * ((q11EdgeS005G028082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082P06AtanDown_exact : rdn q11EdgeS005G028082P06AtanRatio = q11EdgeS005G028082P06AtanDown := by
  have hBridge1 : q11EdgeS005G028082P06AtanRatio = N3.frac (-6531568690380951939733) (90966029659882935919644) := by simp only [q11EdgeS005G028082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (90966029659882935919644 : Nat) := by decide +kernel
  have hInt3 : (-78947446092 : Int) * 90966029659882935919644 ≤ (-6531568690380951939733 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-6531568690380951939733 : Int) * 1099511627776 < ((-78947446092 : Int)+1) * 90966029659882935919644 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G028082P06AtanRatio) = N3.frac (-78947446092) 1099511627776 := root129_rdn_cert (-78947446092 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P06AtanDown = N3.frac (-19736861523) (274877906944) := by simp only [q11EdgeS005G028082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-78947446092 : Int) * 274877906944 = (-19736861523 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G028082P06AtanRatio) = q11EdgeS005G028082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G028082P06AtanUp_exact : rup q11EdgeS005G028082P06AtanRatio = q11EdgeS005G028082P06AtanUp := by
  have hBridge1 : q11EdgeS005G028082P06AtanRatio = N3.frac (-6531568690380951939733) (90966029659882935919644) := by simp only [q11EdgeS005G028082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (90966029659882935919644 : Nat) := by decide +kernel
  have hInt3 : ((-78947446091 : Int)-1) * 90966029659882935919644 < (-6531568690380951939733 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-6531568690380951939733 : Int) * 1099511627776 ≤ (-78947446091 : Int) * 90966029659882935919644 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G028082P06AtanRatio) = N3.frac (-78947446091) 1099511627776 := root129_rup_cert (-78947446091 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082P06AtanUp = N3.frac (-78947446091) (1099511627776) := by simp only [q11EdgeS005G028082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-78947446091 : Int) * 1099511627776 = (-78947446091 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G028082P06AtanRatio) = q11EdgeS005G028082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G028082P06AtanH0 : Rat := ((946486445899530510455571328768106174786376814984854553637520521790817081876288743745249122203725412400064747605044677 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G028082P06AtanH1 : Rat := ((12509468305822067163724687354519912604593718624597582168010775931658182983952109534363493420681 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G028082P06AtanH2 : Rat := ((33092828115359728501089353375769734611014762156814263807708611070118517 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G028082P06AtanH3 : Rat := ((62548144252386392681843509491080809150928622711 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G028082P06AtanH4 : Rat := ((827630607660054856694735 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G028082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082P06AtanP1 : Rat := ((389543702778077879529 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G028082P06AtanP2 : Rat := ((151744296374055479877478539328345037261841 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G028082P06AtanP3 : Rat := ((59111035085003628738204707828787149952108424952945737626752889 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G028082P06AtanP4 : Rat := ((23026331482057187057817796437346813500121129780179535630330065755077754734794709281 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G028082P06AtanP5 : Rat := ((8969762426915982395099744482347862162750941693932861778089584272303533858325996931901905414488496208649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G028082P06AtanP6 : Rat := ((3494114468820529954167665541926963745938670694380382519054515561860690930049734516433257730402887627470028842787569869846321 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G028082P06AtanH6_exact : hsum (-q11EdgeS005G028082P06AtanDown ^ 2) 6 0 = q11EdgeS005G028082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G028082P06AtanDown = N3.frac (-19736861523) (274877906944) := by simp only [q11EdgeS005G028082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19736861523 : Int) * (-19736861523 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (389543702778077879529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P06AtanDown ^ 2) = (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) := pow_two q11EdgeS005G028082P06AtanDown
  have hBridge8 : (q11EdgeS005G028082P06AtanDown ^ 2) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P06AtanDown ^ 2)) = N3.frac (-389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G028082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G028082P06AtanH5_exact : hsum (-q11EdgeS005G028082P06AtanDown ^ 2) 5 1 = q11EdgeS005G028082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G028082P06AtanDown = N3.frac (-19736861523) (274877906944) := by simp only [q11EdgeS005G028082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19736861523 : Int) * (-19736861523 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (389543702778077879529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P06AtanDown ^ 2) = (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) := pow_two q11EdgeS005G028082P06AtanDown
  have hBridge8 : (q11EdgeS005G028082P06AtanDown ^ 2) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P06AtanDown ^ 2)) = N3.frac (-389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-389543702778077879529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH6)) = q11EdgeS005G028082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P06AtanDown ^ 2) 5 0 q11EdgeS005G028082P06AtanH6 q11EdgeS005G028082P06AtanH5 q11EdgeS005G028082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_71997e9a1e011217 : q11EdgeS005G028082P06AtanH4 = N3.frac (827630607660054856694735) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P06AtanH4_exact : hsum (-q11EdgeS005G028082P06AtanDown ^ 2) 4 2 = q11EdgeS005G028082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G028082P06AtanDown = N3.frac (-19736861523) (274877906944) := by simp only [q11EdgeS005G028082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19736861523 : Int) * (-19736861523 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (389543702778077879529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P06AtanDown ^ 2) = (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) := pow_two q11EdgeS005G028082P06AtanDown
  have hBridge8 : (q11EdgeS005G028082P06AtanDown ^ 2) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P06AtanDown ^ 2)) = N3.frac (-389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P06AtanH4 = N3.frac (827630607660054856694735) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_71997e9a1e011217
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-389543702778077879529 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-389543702778077879529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH5) = N3.frac (-389543702778077879529) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-389543702778077879529 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827630607660054856694735 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH5)) = N3.frac (827630607660054856694735) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827630607660054856694735 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827630607660054856694735 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH5)) = q11EdgeS005G028082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P06AtanDown ^ 2) 4 1 q11EdgeS005G028082P06AtanH5 q11EdgeS005G028082P06AtanH4 q11EdgeS005G028082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e2eadd836e10ebc1 : q11EdgeS005G028082P06AtanH3 = N3.frac (62548144252386392681843509491080809150928622711) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P06AtanH3_exact : hsum (-q11EdgeS005G028082P06AtanDown ^ 2) 3 3 = q11EdgeS005G028082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G028082P06AtanDown = N3.frac (-19736861523) (274877906944) := by simp only [q11EdgeS005G028082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19736861523 : Int) * (-19736861523 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (389543702778077879529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P06AtanDown ^ 2) = (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) := pow_two q11EdgeS005G028082P06AtanDown
  have hBridge8 : (q11EdgeS005G028082P06AtanDown ^ 2) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P06AtanDown ^ 2)) = N3.frac (-389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P06AtanH3 = N3.frac (62548144252386392681843509491080809150928622711) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e2eadd836e10ebc1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P06AtanH4 = N3.frac (827630607660054856694735) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_71997e9a1e011217
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-389543702778077879529 : Int) * (827630607660054856694735 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-35822032382263154960153309242425264273175535 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH4) = N3.frac (-35822032382263154960153309242425264273175535) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-35822032382263154960153309242425264273175535 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62548144252386392681843509491080809150928622711 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH4)) = N3.frac (62548144252386392681843509491080809150928622711) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62548144252386392681843509491080809150928622711 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62548144252386392681843509491080809150928622711 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH4)) = q11EdgeS005G028082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P06AtanDown ^ 2) 3 2 q11EdgeS005G028082P06AtanH4 q11EdgeS005G028082P06AtanH3 q11EdgeS005G028082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1ce5892d914fce0a : q11EdgeS005G028082P06AtanH2 = N3.frac (33092828115359728501089353375769734611014762156814263807708611070118517) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P06AtanH2_exact : hsum (-q11EdgeS005G028082P06AtanDown ^ 2) 2 4 = q11EdgeS005G028082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G028082P06AtanDown = N3.frac (-19736861523) (274877906944) := by simp only [q11EdgeS005G028082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19736861523 : Int) * (-19736861523 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (389543702778077879529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P06AtanDown ^ 2) = (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) := pow_two q11EdgeS005G028082P06AtanDown
  have hBridge8 : (q11EdgeS005G028082P06AtanDown ^ 2) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P06AtanDown ^ 2)) = N3.frac (-389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P06AtanH2 = N3.frac (33092828115359728501089353375769734611014762156814263807708611070118517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1ce5892d914fce0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P06AtanH3 = N3.frac (62548144252386392681843509491080809150928622711) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e2eadd836e10ebc1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-389543702778077879529 : Int) * (62548144252386392681843509491080809150928622711 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-24365235713971945188081842287690075781239954351144297802207351383119 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH3) = N3.frac (-24365235713971945188081842287690075781239954351144297802207351383119) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-24365235713971945188081842287690075781239954351144297802207351383119 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33092828115359728501089353375769734611014762156814263807708611070118517 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH3)) = N3.frac (33092828115359728501089353375769734611014762156814263807708611070118517) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33092828115359728501089353375769734611014762156814263807708611070118517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33092828115359728501089353375769734611014762156814263807708611070118517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH3)) = q11EdgeS005G028082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P06AtanDown ^ 2) 2 3 q11EdgeS005G028082P06AtanH3 q11EdgeS005G028082P06AtanH2 q11EdgeS005G028082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9d33a8fd5a30c8f4 : q11EdgeS005G028082P06AtanH1 = N3.frac (12509468305822067163724687354519912604593718624597582168010775931658182983952109534363493420681) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P06AtanH1_exact : hsum (-q11EdgeS005G028082P06AtanDown ^ 2) 1 5 = q11EdgeS005G028082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G028082P06AtanDown = N3.frac (-19736861523) (274877906944) := by simp only [q11EdgeS005G028082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19736861523 : Int) * (-19736861523 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (389543702778077879529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P06AtanDown ^ 2) = (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) := pow_two q11EdgeS005G028082P06AtanDown
  have hBridge8 : (q11EdgeS005G028082P06AtanDown ^ 2) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P06AtanDown ^ 2)) = N3.frac (-389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P06AtanH1 = N3.frac (12509468305822067163724687354519912604593718624597582168010775931658182983952109534363493420681) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9d33a8fd5a30c8f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P06AtanH2 = N3.frac (33092828115359728501089353375769734611014762156814263807708611070118517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1ce5892d914fce0a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-389543702778077879529 : Int) * (33092828115359728501089353375769734611014762156814263807708611070118517 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-12891102799455709229646028693952289161108893461528378635949745454935274196681525242078138493 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH2) = N3.frac (-12891102799455709229646028693952289161108893461528378635949745454935274196681525242078138493) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-12891102799455709229646028693952289161108893461528378635949745454935274196681525242078138493 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12509468305822067163724687354519912604593718624597582168010775931658182983952109534363493420681 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH2)) = N3.frac (12509468305822067163724687354519912604593718624597582168010775931658182983952109534363493420681) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12509468305822067163724687354519912604593718624597582168010775931658182983952109534363493420681 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12509468305822067163724687354519912604593718624597582168010775931658182983952109534363493420681 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH2)) = q11EdgeS005G028082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P06AtanDown ^ 2) 1 4 q11EdgeS005G028082P06AtanH2 q11EdgeS005G028082P06AtanH1 q11EdgeS005G028082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_55575fa292b862fd : q11EdgeS005G028082P06AtanH0 = N3.frac (946486445899530510455571328768106174786376814984854553637520521790817081876288743745249122203725412400064747605044677) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P06AtanH0_exact : hsum (-q11EdgeS005G028082P06AtanDown ^ 2) 0 6 = q11EdgeS005G028082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G028082P06AtanDown = N3.frac (-19736861523) (274877906944) := by simp only [q11EdgeS005G028082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-19736861523 : Int) * (-19736861523 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (389543702778077879529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082P06AtanDown ^ 2) = (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) := pow_two q11EdgeS005G028082P06AtanDown
  have hBridge8 : (q11EdgeS005G028082P06AtanDown ^ 2) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082P06AtanDown ^ 2)) = N3.frac (-389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082P06AtanH0 = N3.frac (946486445899530510455571328768106174786376814984854553637520521790817081876288743745249122203725412400064747605044677) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_55575fa292b862fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082P06AtanH1 = N3.frac (12509468305822067163724687354519912604593718624597582168010775931658182983952109534363493420681) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9d33a8fd5a30c8f4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-389543702778077879529 : Int) * (12509468305822067163724687354519912604593718624597582168010775931658182983952109534363493420681 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1624328201211645589893073641599532398354411210720256809985288248845598250362886591906659554442870206844738411713083 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH1) = N3.frac (-1624328201211645589893073641599532398354411210720256809985288248845598250362886591906659554442870206844738411713083) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1624328201211645589893073641599532398354411210720256809985288248845598250362886591906659554442870206844738411713083 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946486445899530510455571328768106174786376814984854553637520521790817081876288743745249122203725412400064747605044677 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH1)) = N3.frac (946486445899530510455571328768106174786376814984854553637520521790817081876288743745249122203725412400064747605044677) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946486445899530510455571328768106174786376814984854553637520521790817081876288743745249122203725412400064747605044677 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946486445899530510455571328768106174786376814984854553637520521790817081876288743745249122203725412400064747605044677 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082P06AtanDown ^ 2)) * q11EdgeS005G028082P06AtanH1)) = q11EdgeS005G028082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082P06AtanDown ^ 2) 0 5 q11EdgeS005G028082P06AtanH1 q11EdgeS005G028082P06AtanH0 q11EdgeS005G028082P06AtanH1_exact hBridge33
theorem q11EdgeS005G028082P06AtanP0_exact : (q11EdgeS005G028082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G028082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e1b9eedbbabb4e77 : q11EdgeS005G028082P06AtanP1 = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P06AtanP1_exact : (q11EdgeS005G028082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G028082P06AtanP1 = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e1b9eedbbabb4e77
  have hBridge2 : q11EdgeS005G028082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082P06AtanDown = N3.frac (-19736861523) (274877906944) := by simp only [q11EdgeS005G028082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19736861523 : Int) * (-19736861523 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (389543702778077879529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P06AtanDown ^ 2) = (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) := pow_two q11EdgeS005G028082P06AtanDown
  have hBridge10 : (q11EdgeS005G028082P06AtanDown ^ 2) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (389543702778077879529 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (389543702778077879529 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P06AtanP0 * (q11EdgeS005G028082P06AtanDown ^ 2)) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (389543702778077879529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (389543702778077879529 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P06AtanP0 * (q11EdgeS005G028082P06AtanDown ^ 2)) = q11EdgeS005G028082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P06AtanDown ^ 2) 0 q11EdgeS005G028082P06AtanP0 q11EdgeS005G028082P06AtanP1 q11EdgeS005G028082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f429b9f481d0ee03 : q11EdgeS005G028082P06AtanP2 = N3.frac (151744296374055479877478539328345037261841) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P06AtanP2_exact : (q11EdgeS005G028082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G028082P06AtanP2 = N3.frac (151744296374055479877478539328345037261841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f429b9f481d0ee03
  have hBridge2 : q11EdgeS005G028082P06AtanP1 = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e1b9eedbbabb4e77
  have hBridge3 : q11EdgeS005G028082P06AtanDown = N3.frac (-19736861523) (274877906944) := by simp only [q11EdgeS005G028082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19736861523 : Int) * (-19736861523 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (389543702778077879529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P06AtanDown ^ 2) = (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) := pow_two q11EdgeS005G028082P06AtanDown
  have hBridge10 : (q11EdgeS005G028082P06AtanDown ^ 2) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (389543702778077879529 : Int) * (389543702778077879529 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (151744296374055479877478539328345037261841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P06AtanP1 * (q11EdgeS005G028082P06AtanDown ^ 2)) = N3.frac (151744296374055479877478539328345037261841) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151744296374055479877478539328345037261841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (151744296374055479877478539328345037261841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P06AtanP1 * (q11EdgeS005G028082P06AtanDown ^ 2)) = q11EdgeS005G028082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P06AtanDown ^ 2) 1 q11EdgeS005G028082P06AtanP1 q11EdgeS005G028082P06AtanP2 q11EdgeS005G028082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aae4d6b72da85980 : q11EdgeS005G028082P06AtanP3 = N3.frac (59111035085003628738204707828787149952108424952945737626752889) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P06AtanP3_exact : (q11EdgeS005G028082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G028082P06AtanP3 = N3.frac (59111035085003628738204707828787149952108424952945737626752889) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_aae4d6b72da85980
  have hBridge2 : q11EdgeS005G028082P06AtanP2 = N3.frac (151744296374055479877478539328345037261841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f429b9f481d0ee03
  have hBridge3 : q11EdgeS005G028082P06AtanDown = N3.frac (-19736861523) (274877906944) := by simp only [q11EdgeS005G028082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19736861523 : Int) * (-19736861523 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (389543702778077879529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P06AtanDown ^ 2) = (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) := pow_two q11EdgeS005G028082P06AtanDown
  have hBridge10 : (q11EdgeS005G028082P06AtanDown ^ 2) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151744296374055479877478539328345037261841 : Int) * (389543702778077879529 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (59111035085003628738204707828787149952108424952945737626752889 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P06AtanP2 * (q11EdgeS005G028082P06AtanDown ^ 2)) = N3.frac (59111035085003628738204707828787149952108424952945737626752889) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59111035085003628738204707828787149952108424952945737626752889 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (59111035085003628738204707828787149952108424952945737626752889 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P06AtanP2 * (q11EdgeS005G028082P06AtanDown ^ 2)) = q11EdgeS005G028082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P06AtanDown ^ 2) 2 q11EdgeS005G028082P06AtanP2 q11EdgeS005G028082P06AtanP3 q11EdgeS005G028082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_baa00fbe11493713 : q11EdgeS005G028082P06AtanP4 = N3.frac (23026331482057187057817796437346813500121129780179535630330065755077754734794709281) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P06AtanP4_exact : (q11EdgeS005G028082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G028082P06AtanP4 = N3.frac (23026331482057187057817796437346813500121129780179535630330065755077754734794709281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_baa00fbe11493713
  have hBridge2 : q11EdgeS005G028082P06AtanP3 = N3.frac (59111035085003628738204707828787149952108424952945737626752889) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_aae4d6b72da85980
  have hBridge3 : q11EdgeS005G028082P06AtanDown = N3.frac (-19736861523) (274877906944) := by simp only [q11EdgeS005G028082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19736861523 : Int) * (-19736861523 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (389543702778077879529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P06AtanDown ^ 2) = (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) := pow_two q11EdgeS005G028082P06AtanDown
  have hBridge10 : (q11EdgeS005G028082P06AtanDown ^ 2) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59111035085003628738204707828787149952108424952945737626752889 : Int) * (389543702778077879529 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (23026331482057187057817796437346813500121129780179535630330065755077754734794709281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P06AtanP3 * (q11EdgeS005G028082P06AtanDown ^ 2)) = N3.frac (23026331482057187057817796437346813500121129780179535630330065755077754734794709281) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23026331482057187057817796437346813500121129780179535630330065755077754734794709281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (23026331482057187057817796437346813500121129780179535630330065755077754734794709281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P06AtanP3 * (q11EdgeS005G028082P06AtanDown ^ 2)) = q11EdgeS005G028082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P06AtanDown ^ 2) 3 q11EdgeS005G028082P06AtanP3 q11EdgeS005G028082P06AtanP4 q11EdgeS005G028082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8f4fc41e4de9c047 : q11EdgeS005G028082P06AtanP5 = N3.frac (8969762426915982395099744482347862162750941693932861778089584272303533858325996931901905414488496208649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P06AtanP5_exact : (q11EdgeS005G028082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G028082P06AtanP5 = N3.frac (8969762426915982395099744482347862162750941693932861778089584272303533858325996931901905414488496208649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8f4fc41e4de9c047
  have hBridge2 : q11EdgeS005G028082P06AtanP4 = N3.frac (23026331482057187057817796437346813500121129780179535630330065755077754734794709281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_baa00fbe11493713
  have hBridge3 : q11EdgeS005G028082P06AtanDown = N3.frac (-19736861523) (274877906944) := by simp only [q11EdgeS005G028082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19736861523 : Int) * (-19736861523 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (389543702778077879529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P06AtanDown ^ 2) = (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) := pow_two q11EdgeS005G028082P06AtanDown
  have hBridge10 : (q11EdgeS005G028082P06AtanDown ^ 2) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23026331482057187057817796437346813500121129780179535630330065755077754734794709281 : Int) * (389543702778077879529 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (8969762426915982395099744482347862162750941693932861778089584272303533858325996931901905414488496208649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P06AtanP4 * (q11EdgeS005G028082P06AtanDown ^ 2)) = N3.frac (8969762426915982395099744482347862162750941693932861778089584272303533858325996931901905414488496208649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8969762426915982395099744482347862162750941693932861778089584272303533858325996931901905414488496208649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (8969762426915982395099744482347862162750941693932861778089584272303533858325996931901905414488496208649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P06AtanP4 * (q11EdgeS005G028082P06AtanDown ^ 2)) = q11EdgeS005G028082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P06AtanDown ^ 2) 4 q11EdgeS005G028082P06AtanP4 q11EdgeS005G028082P06AtanP5 q11EdgeS005G028082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_20113e76a39d5f52 : q11EdgeS005G028082P06AtanP6 = N3.frac (3494114468820529954167665541926963745938670694380382519054515561860690930049734516433257730402887627470028842787569869846321) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P06AtanP6_exact : (q11EdgeS005G028082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G028082P06AtanP6 = N3.frac (3494114468820529954167665541926963745938670694380382519054515561860690930049734516433257730402887627470028842787569869846321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_20113e76a39d5f52
  have hBridge2 : q11EdgeS005G028082P06AtanP5 = N3.frac (8969762426915982395099744482347862162750941693932861778089584272303533858325996931901905414488496208649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8f4fc41e4de9c047
  have hBridge3 : q11EdgeS005G028082P06AtanDown = N3.frac (-19736861523) (274877906944) := by simp only [q11EdgeS005G028082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-19736861523 : Int) * (-19736861523 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (389543702778077879529 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082P06AtanDown ^ 2) = (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanDown) := pow_two q11EdgeS005G028082P06AtanDown
  have hBridge10 : (q11EdgeS005G028082P06AtanDown ^ 2) = N3.frac (389543702778077879529) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8969762426915982395099744482347862162750941693932861778089584272303533858325996931901905414488496208649 : Int) * (389543702778077879529 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (3494114468820529954167665541926963745938670694380382519054515561860690930049734516433257730402887627470028842787569869846321 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082P06AtanP5 * (q11EdgeS005G028082P06AtanDown ^ 2)) = N3.frac (3494114468820529954167665541926963745938670694380382519054515561860690930049734516433257730402887627470028842787569869846321) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3494114468820529954167665541926963745938670694380382519054515561860690930049734516433257730402887627470028842787569869846321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (3494114468820529954167665541926963745938670694380382519054515561860690930049734516433257730402887627470028842787569869846321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082P06AtanP5 * (q11EdgeS005G028082P06AtanDown ^ 2)) = q11EdgeS005G028082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082P06AtanDown ^ 2) 5 q11EdgeS005G028082P06AtanP5 q11EdgeS005G028082P06AtanP6 q11EdgeS005G028082P06AtanP5_exact hBridge19
def q11EdgeS005G028082P06AtanSeries : QI := ⟨((-18349131618302798860327299930742620871012594116304824846828592044910658737797178045689778232552798250885520641678267580311174664046945439877754660496483 : Rat) / (5005 * 2 ^ 494)), ((-18349131618069924778763800333006210910691234106610460702842428147265960708556085803313524919611919340957601413441565045793276237994328966426508448586653 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G028082P06AtanShifted : QI := ⟨((13959914680317859117077544514323973115548686252879169042527565022831546038266712978386187120503522033456530779304929638783374525004938649246963838987736140332535498509 : Rat) / (477313995361328125 * 2 ^ 494)), ((13959914680340067720156337942041137911424210319346843773203916186948563744218036751069034742062458936907284464271553589556383716639334207568858380268067269752684689651 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G028082P06AtanPositive : QI := ⟨((24388013344422961646530550308775721322169453608122023260330303221538082593729380966123876610816825801737138003936807569891162446660895393839357930568497801166982858509 : Rat) / (477313995361328125 * 2 ^ 494)), ((24388013344445170249731408982542351283029859660020282345383777305217898585696720993360825682006957446818377095511500093442725808531717828314312761835351101430553786611 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G028082P06AtanValue : QI := ⟨((-1098384065835 : Rat) / 1099511627776), ((-1098384065833 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_04c98b345610dd83 : q11EdgeS005G028082P06AtanSeries.lo = N3.frac (-18349131618302798860327299930742620871012594116304824846828592044910658737797178045689778232552798250885520641678267580311174664046945439877754660496483) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6608ea0e6db26e90 : q11EdgeS005G028082P06AtanSeries.hi = N3.frac (-18349131618069924778763800333006210910691234106610460702842428147265960708556085803313524919611919340957601413441565045793276237994328966426508448586653) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P06AtanSeries_exact : atser q11EdgeS005G028082P06AtanRatio = q11EdgeS005G028082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G028082P06AtanRatio q11EdgeS005G028082P06AtanDown q11EdgeS005G028082P06AtanUp q11EdgeS005G028082P06AtanH0 q11EdgeS005G028082P06AtanP6 q11EdgeS005G028082P06AtanSeries
    q11EdgeS005G028082P06AtanDown_exact q11EdgeS005G028082P06AtanUp_exact q11EdgeS005G028082P06AtanH0_exact q11EdgeS005G028082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P06AtanDown = N3.frac (-19736861523) (274877906944) := by simp only [q11EdgeS005G028082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082P06AtanUp = N3.frac (-78947446091) (1099511627776) := by simp only [q11EdgeS005G028082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082P06AtanH0 = N3.frac (946486445899530510455571328768106174786376814984854553637520521790817081876288743745249122203725412400064747605044677) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_55575fa292b862fd
  have hBridge7 : q11EdgeS005G028082P06AtanP6 = N3.frac (3494114468820529954167665541926963745938670694380382519054515561860690930049734516433257730402887627470028842787569869846321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_20113e76a39d5f52
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-19736861523 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-19736861523 : Int) * (946486445899530510455571328768106174786376814984854553637520521790817081876288743745249122203725412400064747605044677 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-18680671916115464855575114959745217750719953304253865667439718475656060718015263952463614314072233059256144999714712686177263071 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanH0) = N3.frac (-18680671916115464855575114959745217750719953304253865667439718475656060718015263952463614314072233059256144999714712686177263071) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G028082P06AtanDown) = N3.frac (19736861523) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-19736861523) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (19736861523 : Int) * (3494114468820529954167665541926963745938670694380382519054515561860690930049734516433257730402887627470028842787569869846321 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (68962853416621500844880751525191234033432897145683864066348882532292997103493689653756575696731060102705970102914203826843970868006883 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G028082P06AtanDown) * q11EdgeS005G028082P06AtanP6) = N3.frac (68962853416621500844880751525191234033432897145683864066348882532292997103493689653756575696731060102705970102914203826843970868006883) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68962853416621500844880751525191234033432897145683864066348882532292997103493689653756575696731060102705970102914203826843970868006883 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (68962853416621500844880751525191234033432897145683864066348882532292997103493689653756575696731060102705970102914203826843970868006883 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G028082P06AtanDown) * q11EdgeS005G028082P06AtanP6) / (13 : Rat)) = N3.frac (68962853416621500844880751525191234033432897145683864066348882532292997103493689653756575696731060102705970102914203826843970868006883) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-18680671916115464855575114959745217750719953304253865667439718475656060718015263952463614314072233059256144999714712686177263071 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (68962853416621500844880751525191234033432897145683864066348882532292997103493689653756575696731060102705970102914203826843970868006883 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-18349131618302798860327299930742620871012594116304824846828592044910658737797178045689778232552798250885520641678267580311174664046945439877754660496483 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanH0) - (((-q11EdgeS005G028082P06AtanDown) * q11EdgeS005G028082P06AtanP6) / (13 : Rat))) = N3.frac (-18349131618302798860327299930742620871012594116304824846828592044910658737797178045689778232552798250885520641678267580311174664046945439877754660496483) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-18680671916115464855575114959745217750719953304253865667439718475656060718015263952463614314072233059256144999714712686177263071 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (68962853416621500844880751525191234033432897145683864066348882532292997103493689653756575696731060102705970102914203826843970868006883 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-18349131618302745758930169132186970312833919719054619103497789868335327649157628180082008542411764858322234158761988496714195420109998770020186295196573 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanH0) + (((-q11EdgeS005G028082P06AtanDown) * q11EdgeS005G028082P06AtanP6) / (13 : Rat))) = N3.frac (-18349131618302745758930169132186970312833919719054619103497789868335327649157628180082008542411764858322234158761988496714195420109998770020186295196573) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-78947446091 : Int) * 274877906944 - (-19736861523 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G028082P06AtanUp - q11EdgeS005G028082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-18349131618302745758930169132186970312833919719054619103497789868335327649157628180082008542411764858322234158761988496714195420109998770020186295196573 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-18349131618069924778763800333006210910691234106610460702842428147265960708556085803313524919611919340957601413441565045793276237994328966426508448586653 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanH0) + (((-q11EdgeS005G028082P06AtanDown) * q11EdgeS005G028082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P06AtanUp - q11EdgeS005G028082P06AtanDown)) = N3.frac (-18349131618069924778763800333006210910691234106610460702842428147265960708556085803313524919611919340957601413441565045793276237994328966426508448586653) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G028082P06AtanSeries.lo = N3.frac (-18349131618302798860327299930742620871012594116304824846828592044910658737797178045689778232552798250885520641678267580311174664046945439877754660496483) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_04c98b345610dd83
  have hBridge53 : q11EdgeS005G028082P06AtanSeries.hi = N3.frac (-18349131618069924778763800333006210910691234106610460702842428147265960708556085803313524919611919340957601413441565045793276237994328966426508448586653) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6608ea0e6db26e90
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-18349131618302798860327299930742620871012594116304824846828592044910658737797178045689778232552798250885520641678267580311174664046945439877754660496483 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-18349131618302798860327299930742620871012594116304824846828592044910658737797178045689778232552798250885520641678267580311174664046945439877754660496483 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanH0) - (((-q11EdgeS005G028082P06AtanDown) * q11EdgeS005G028082P06AtanP6) / (13 : Rat))) = q11EdgeS005G028082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-18349131618069924778763800333006210910691234106610460702842428147265960708556085803313524919611919340957601413441565045793276237994328966426508448586653 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-18349131618069924778763800333006210910691234106610460702842428147265960708556085803313524919611919340957601413441565045793276237994328966426508448586653 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G028082P06AtanDown * q11EdgeS005G028082P06AtanH0) + (((-q11EdgeS005G028082P06AtanDown) * q11EdgeS005G028082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G028082P06AtanUp - q11EdgeS005G028082P06AtanDown)) = q11EdgeS005G028082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1b7f409bfb334649 : q11EdgeS005G028082P06AtanShifted.lo = N3.frac (13959914680317859117077544514323973115548686252879169042527565022831546038266712978386187120503522033456530779304929638783374525004938649246963838987736140332535498509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5058b67ae91e707 : q11EdgeS005G028082P06AtanShifted.hi = N3.frac (13959914680340067720156337942041137911424210319346843773203916186948563744218036751069034742062458936907284464271553589556383716639334207568858380268067269752684689651) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P06AtanShifted_exact : atanS q11EdgeS005G028082P06AtanReduced = q11EdgeS005G028082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G028082P06AtanReduced q11EdgeS005G028082P06AtanRatio q11EdgeS005G028082P06AtanIndex q11EdgeS005G028082P06AtanSeries q11EdgeS005G028082P06AtanShifted
    q11EdgeS005G028082P06AtanIndex_exact q11EdgeS005G028082P06AtanRatio_exact q11EdgeS005G028082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082P06AtanSeries.lo = N3.frac (-18349131618302798860327299930742620871012594116304824846828592044910658737797178045689778232552798250885520641678267580311174664046945439877754660496483) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_04c98b345610dd83
  have hBridge9 : q11EdgeS005G028082P06AtanSeries.hi = N3.frac (-18349131618069924778763800333006210910691234106610460702842428147265960708556085803313524919611919340957601413441565045793276237994328966426508448586653) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6608ea0e6db26e90
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-18349131618302798860327299930742620871012594116304824846828592044910658737797178045689778232552798250885520641678267580311174664046945439877754660496483 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (13959914680317859117077544514323973115548686252879169042527565022831546038266712978386187120503522033456530779304929638783374525004938649246963838987736140332535498509 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G028082P06AtanSeries.lo) = N3.frac (13959914680317859117077544514323973115548686252879169042527565022831546038266712978386187120503522033456530779304929638783374525004938649246963838987736140332535498509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-18349131618069924778763800333006210910691234106610460702842428147265960708556085803313524919611919340957601413441565045793276237994328966426508448586653 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (13959914680340067720156337942041137911424210319346843773203916186948563744218036751069034742062458936907284464271553589556383716639334207568858380268067269752684689651 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G028082P06AtanSeries.hi) = N3.frac (13959914680340067720156337942041137911424210319346843773203916186948563744218036751069034742062458936907284464271553589556383716639334207568858380268067269752684689651) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G028082P06AtanShifted.lo = N3.frac (13959914680317859117077544514323973115548686252879169042527565022831546038266712978386187120503522033456530779304929638783374525004938649246963838987736140332535498509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b7f409bfb334649
  have hBridge21 : q11EdgeS005G028082P06AtanShifted.hi = N3.frac (13959914680340067720156337942041137911424210319346843773203916186948563744218036751069034742062458936907284464271553589556383716639334207568858380268067269752684689651) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a5058b67ae91e707
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (13959914680317859117077544514323973115548686252879169042527565022831546038266712978386187120503522033456530779304929638783374525004938649246963838987736140332535498509 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (13959914680317859117077544514323973115548686252879169042527565022831546038266712978386187120503522033456530779304929638783374525004938649246963838987736140332535498509 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G028082P06AtanSeries.lo) = q11EdgeS005G028082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (13959914680340067720156337942041137911424210319346843773203916186948563744218036751069034742062458936907284464271553589556383716639334207568858380268067269752684689651 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (13959914680340067720156337942041137911424210319346843773203916186948563744218036751069034742062458936907284464271553589556383716639334207568858380268067269752684689651 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G028082P06AtanSeries.hi) = q11EdgeS005G028082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G028082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dbda83694a3364b9 : q11EdgeS005G028082P06AtanPositive.lo = N3.frac (24388013344422961646530550308775721322169453608122023260330303221538082593729380966123876610816825801737138003936807569891162446660895393839357930568497801166982858509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e531e363af9d6377 : q11EdgeS005G028082P06AtanPositive.hi = N3.frac (24388013344445170249731408982542351283029859660020282345383777305217898585696720993360825682006957446818377095511500093442725808531717828314312761835351101430553786611) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G028082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082P06AtanPositive_exact : atanP q11EdgeS005G028082P06AtanMagnitude = q11EdgeS005G028082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082P06AtanMagnitude q11EdgeS005G028082P06AtanReduced q11EdgeS005G028082P06AtanShifted q11EdgeS005G028082P06AtanPositive
    q11EdgeS005G028082P06AtanReduced_exact q11EdgeS005G028082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P06AtanMagnitude = N3.frac (15338352988426983979911) (9870872568725000000000) := by simp only [q11EdgeS005G028082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9870872568725000000000 < (15338352988426983979911 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G028082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G028082P06AtanShifted.lo = N3.frac (13959914680317859117077544514323973115548686252879169042527565022831546038266712978386187120503522033456530779304929638783374525004938649246963838987736140332535498509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b7f409bfb334649
  have hBridge24 : q11EdgeS005G028082P06AtanShifted.hi = N3.frac (13959914680340067720156337942041137911424210319346843773203916186948563744218036751069034742062458936907284464271553589556383716639334207568858380268067269752684689651) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a5058b67ae91e707
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (13959914680340067720156337942041137911424210319346843773203916186948563744218036751069034742062458936907284464271553589556383716639334207568858380268067269752684689651 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (24388013344422961646530550308775721322169453608122023260330303221538082593729380966123876610816825801737138003936807569891162446660895393839357930568497801166982858509 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082P06AtanShifted.hi) = N3.frac (24388013344422961646530550308775721322169453608122023260330303221538082593729380966123876610816825801737138003936807569891162446660895393839357930568497801166982858509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (13959914680317859117077544514323973115548686252879169042527565022831546038266712978386187120503522033456530779304929638783374525004938649246963838987736140332535498509 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (24388013344445170249731408982542351283029859660020282345383777305217898585696720993360825682006957446818377095511500093442725808531717828314312761835351101430553786611 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082P06AtanShifted.lo) = N3.frac (24388013344445170249731408982542351283029859660020282345383777305217898585696720993360825682006957446818377095511500093442725808531717828314312761835351101430553786611) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G028082P06AtanPositive.lo = N3.frac (24388013344422961646530550308775721322169453608122023260330303221538082593729380966123876610816825801737138003936807569891162446660895393839357930568497801166982858509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dbda83694a3364b9
  have hBridge46 : q11EdgeS005G028082P06AtanPositive.hi = N3.frac (24388013344445170249731408982542351283029859660020282345383777305217898585696720993360825682006957446818377095511500093442725808531717828314312761835351101430553786611) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e531e363af9d6377
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (24388013344422961646530550308775721322169453608122023260330303221538082593729380966123876610816825801737138003936807569891162446660895393839357930568497801166982858509 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (24388013344422961646530550308775721322169453608122023260330303221538082593729380966123876610816825801737138003936807569891162446660895393839357930568497801166982858509 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082P06AtanShifted.hi) = q11EdgeS005G028082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (24388013344445170249731408982542351283029859660020282345383777305217898585696720993360825682006957446818377095511500093442725808531717828314312761835351101430553786611 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (24388013344445170249731408982542351283029859660020282345383777305217898585696720993360825682006957446818377095511500093442725808531717828314312761835351101430553786611 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082P06AtanShifted.lo) = q11EdgeS005G028082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G028082P06AtanValue_exact : atanI q11EdgeS005G028082P06AtanArgument = q11EdgeS005G028082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G028082P06AtanArgument q11EdgeS005G028082P06AtanMagnitude q11EdgeS005G028082P06AtanPositive q11EdgeS005G028082P06AtanValue
    q11EdgeS005G028082P06AtanMagnitude_exact q11EdgeS005G028082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P06AtanArgument = N3.frac (-15338352988426983979911) (9870872568725000000000) := by simp only [q11EdgeS005G028082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-15338352988426983979911 : Int) * 1 < (0 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G028082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082P06AtanPositive.lo = N3.frac (24388013344422961646530550308775721322169453608122023260330303221538082593729380966123876610816825801737138003936807569891162446660895393839357930568497801166982858509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dbda83694a3364b9
  have hBridge10 : q11EdgeS005G028082P06AtanPositive.hi = N3.frac (24388013344445170249731408982542351283029859660020282345383777305217898585696720993360825682006957446818377095511500093442725808531717828314312761835351101430553786611) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e531e363af9d6377
  have hBridge11 : (-q11EdgeS005G028082P06AtanPositive.hi) = N3.frac (-24388013344445170249731408982542351283029859660020282345383777305217898585696720993360825682006957446818377095511500093442725808531717828314312761835351101430553786611) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (24388013344445170249731408982542351283029859660020282345383777305217898585696720993360825682006957446818377095511500093442725808531717828314312761835351101430553786611) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1098384065835 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (-24388013344445170249731408982542351283029859660020282345383777305217898585696720993360825682006957446818377095511500093442725808531717828314312761835351101430553786611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18524979795120375789366638073987179788669810100199497032838591866338381677106484425851920090347766899814599264485461090917094538221994224181453485617323862218835492864 rfl
  have hInt14 : (-24388013344445170249731408982542351283029859660020282345383777305217898585696720993360825682006957446818377095511500093442725808531717828314312761835351101430553786611 : Int) * 1099511627776 < ((-1098384065835 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5888069414772657207609759012129691086754773812360160170364659044481908249132463900245161231265947655896234782799914139694963459082439944502893906382676137781164507135 rfl
  have hBridge15 : (rdn (-q11EdgeS005G028082P06AtanPositive.hi)) = N3.frac (-1098384065835) 1099511627776 := root129_rdn_cert (-1098384065835 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G028082P06AtanPositive.lo) = N3.frac (-24388013344422961646530550308775721322169453608122023260330303221538082593729380966123876610816825801737138003936807569891162446660895393839357930568497801166982858509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (24388013344422961646530550308775721322169453608122023260330303221538082593729380966123876610816825801737138003936807569891162446660895393839357930568497801166982858509) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-1098384065833 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (-24388013344422961646530550308775721322169453608122023260330303221538082593729380966123876610816825801737138003936807569891162446660895393839357930568497801166982858509 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18530548041234747066466098403346536544221607535365561580259858279684265727045585016027789439735949680437468874076734540495944110334246485790398499813884854079917654015 rfl
  have hInt19 : (-24388013344422961646530550308775721322169453608122023260330303221538082593729380966123876610816825801737138003936807569891162446660895393839357930568497801166982858509 : Int) * 1099511627776 ≤ (-1098384065833 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5882501168658285930510298682770334331202976377194095622943392631136024199193363310069291881877764875273365173208640690116113886970187682893948892186115145920082345984 rfl
  have hBridge20 : (rup (-q11EdgeS005G028082P06AtanPositive.lo)) = N3.frac (-1098384065833) 1099511627776 := root129_rup_cert (-1098384065833 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G028082P06AtanValue.lo = N3.frac (-1098384065835) (1099511627776) := by simp only [q11EdgeS005G028082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G028082P06AtanValue.hi = N3.frac (-1098384065833) (1099511627776) := by simp only [q11EdgeS005G028082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1098384065835 : Int) * 1099511627776 = (-1098384065835 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G028082P06AtanPositive.hi)) = q11EdgeS005G028082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1098384065833 : Int) * 1099511627776 = (-1098384065833 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G028082P06AtanPositive.lo)) = q11EdgeS005G028082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G028082P06 : EV := ⟨⟨((30505130349 : Rat) / 137438953472), ((122020521399 : Rat) / 549755813888)⟩, ⟨((68138267267 : Rat) / 549755813888), ((272553069077 : Rat) / 2199023255552)⟩, ⟨((-1098384065835 : Rat) / 1099511627776), ((-1098384065833 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G028082P06AtU_exact : edge q11EdgeS005G028082P06U q11EdgeS005G028082Y = q11EdgeS005G028082P06 := by
  refine q11Edge082_exact q11EdgeS005G028082P06U q11EdgeS005G028082Y q11EdgeS005G028082P06LogArgument q11EdgeS005G028082P06AtanArgument q11EdgeS005G028082P06LogValue q11EdgeS005G028082P06AtanValue q11EdgeS005G028082P06
    q11EdgeS005G028082P06LogArgument_exact q11EdgeS005G028082P06AtanArgument_exact q11EdgeS005G028082P06LogValue_exact q11EdgeS005G028082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082P06U = N3.frac (-15338352988426983979911) (16113808892737770805000) := by simp only [q11EdgeS005G028082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-15338352988426983979911 : Int) * 1 < (0 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge19 : q11EdgeS005G028082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3222761778547554161 ≤ (1974174513745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G028082P06LogValue.lo = N3.frac (68138267267) (274877906944) := by simp only [q11EdgeS005G028082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G028082P06LogValue.hi = N3.frac (272553069077) (1099511627776) := by simp only [q11EdgeS005G028082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (68138267267 : Int) * (549755813888 : Int) = (68138267267 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P06LogValue.lo) = N3.frac (68138267267) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (272553069077 : Int) * (2199023255552 : Int) = (272553069077 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P06LogValue.hi) = N3.frac (272553069077) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G028082P06AtanValue.lo = N3.frac (-1098384065835) (1099511627776) := by simp only [q11EdgeS005G028082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G028082P06AtanValue.hi = N3.frac (-1098384065833) (1099511627776) := by simp only [q11EdgeS005G028082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((272553069077 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1926470186475 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1926470186475) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1417385619626039245033852790374400 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-15338352988426983979911 : Int) * (-1926470186475 : Int) * (1417385619626039245033852790374400 : Int) = (1181955189673372213788039272956149 : Int) * 16113808892737770805000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P06LogValue.hi) - (1 : Rat))) = N3.frac (1181955189673372213788039272956149) (1417385619626039245033852790374400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1974174513745000000 : Int) * (-1098384065835 : Int) * (55366625766642158009134874624 : Int) = (-33881278579297924881282421875 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G028082Y * q11EdgeS005G028082P06AtanValue.lo) = N3.frac (-33881278579297924881282421875) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1417385619626039245033852790374400 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1417385619626039245033852790374400 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1181955189673372213788039272956149 : Int) * 55366625766642158009134874624 + (-33881278579297924881282421875 : Int) * 1417385619626039245033852790374400) * (1417385619626039245033852790374400 : Int) = (314594458043345336827209272956149 : Int) * 1417385619626039245033852790374400 * 55366625766642158009134874624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P06AtanValue.lo)) = N3.frac (314594458043345336827209272956149) (1417385619626039245033852790374400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((68138267267 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-481617546621 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P06LogValue.lo) - (1 : Rat)) = N3.frac (-481617546621) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (8858660122662745281461579939840000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-15338352988426983979911 : Int) * (-481617546621 : Int) * (8858660122662745281461579939840000 : Int) = (7387219935493087630399206169930731 : Int) * 16113808892737770805000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P06LogValue.lo) - (1 : Rat))) = N3.frac (7387219935493087630399206169930731) (8858660122662745281461579939840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1974174513745000000 : Int) * (-1098384065833 : Int) * (55366625766642158009134874624 : Int) = (-33881278579236231927727890625 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G028082Y * q11EdgeS005G028082P06AtanValue.hi) = N3.frac (-33881278579236231927727890625) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8858660122662745281461579939840000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (8858660122662745281461579939840000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((7387219935493087630399206169930731 : Int) * 55366625766642158009134874624 + (-33881278579236231927727890625 : Int) * 8858660122662745281461579939840000) * (8858660122662745281461579939840000 : Int) = (1966215362815290521962743669930731 : Int) * 8858660122662745281461579939840000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P06AtanValue.hi)) = N3.frac (1966215362815290521962743669930731) (8858660122662745281461579939840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1417385619626039245033852790374400 : Nat) := by decide +kernel
  have hInt79 : (244041042792 : Int) * 1417385619626039245033852790374400 ≤ (314594458043345336827209272956149 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (314594458043345336827209272956149 : Int) * 1099511627776 < ((244041042792 : Int)+1) * 1417385619626039245033852790374400 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P06AtanValue.lo))) = N3.frac (244041042792) 1099511627776 := root129_rdn_cert (244041042792 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8858660122662745281461579939840000 : Nat) := by decide +kernel
  have hInt83 : ((244041042798 : Int)-1) * 8858660122662745281461579939840000 < (1966215362815290521962743669930731 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1966215362815290521962743669930731 : Int) * 1099511627776 ≤ (244041042798 : Int) * 8858660122662745281461579939840000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P06AtanValue.hi))) = N3.frac (244041042798) 1099511627776 := root129_rup_cert (244041042798 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G028082P06.g.lo = N3.frac (30505130349) (137438953472) := by simp only [q11EdgeS005G028082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (244041042792 : Int) * 137438953472 = (30505130349 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P06AtanValue.lo))) = q11EdgeS005G028082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G028082P06.g.hi = N3.frac (122020521399) (549755813888) := by simp only [q11EdgeS005G028082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (244041042798 : Int) * 549755813888 = (122020521399 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082P06AtanValue.hi))) = q11EdgeS005G028082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G028082P06.l.lo = N3.frac (68138267267) (549755813888) := by simp only [q11EdgeS005G028082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (68138267267 : Int) * 549755813888 = (68138267267 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P06LogValue.lo) = q11EdgeS005G028082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G028082P06.l.hi = N3.frac (272553069077) (2199023255552) := by simp only [q11EdgeS005G028082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (272553069077 : Int) * 2199023255552 = (272553069077 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082P06LogValue.hi) = q11EdgeS005G028082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G028082P06.a.lo = N3.frac (-1098384065835) (1099511627776) := by simp only [q11EdgeS005G028082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1098384065835 : Int) * 1099511627776 = (-1098384065835 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G028082P06AtanValue.lo = q11EdgeS005G028082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G028082P06.a.hi = N3.frac (-1098384065833) (1099511627776) := by simp only [q11EdgeS005G028082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1098384065833 : Int) * 1099511627776 = (-1098384065833 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G028082P06AtanValue.hi = q11EdgeS005G028082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G028082P06_exact : edge (q11EdgeS005G028082X - pinnedEdge 6) q11EdgeS005G028082Y = q11EdgeS005G028082P06 := by
  rw [q11EdgeS005G028082P06U_exact]
  exact q11EdgeS005G028082P06AtU_exact

end Li2Lean.P0.Q11Data
end
