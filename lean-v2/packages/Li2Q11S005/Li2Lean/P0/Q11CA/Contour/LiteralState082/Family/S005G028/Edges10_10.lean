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

def q11EdgeS005G028082F01U : Rat := ((24946169243417443032589 : Rat) / 16113808892737770805000)
def q11EdgeS005G028082F01LogArgument : Rat := ((719745485189234081977852600605711100916042921 : Rat) / 259654837031674863180278301880710348025000000)
def q11EdgeS005G028082F01AtanArgument : Rat := ((24946169243417443032589 : Rat) / 9870872568725000000000)
theorem q11EdgeS005G028082F01U_exact : q11EdgeS005G028082X + frequencyEdge 1 = q11EdgeS005G028082F01U := by
  have hBridge1 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((775455904310786825089 : Int) * 2 + (3 : Int) * 16113808892737770805000) * (16113808892737770805000 : Int) = (24946169243417443032589 : Int) * 16113808892737770805000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082X + frequencyEdge 1) = N3.frac (24946169243417443032589) (16113808892737770805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G028082F01U = N3.frac (24946169243417443032589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (24946169243417443032589 : Int) * 16113808892737770805000 = (24946169243417443032589 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G028082X + frequencyEdge 1) = q11EdgeS005G028082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G028082F01LogArgument_exact : q11EdgeS005G028082F01U ^ 2 + q11EdgeS005G028082Y ^ 2 = q11EdgeS005G028082F01LogArgument := by
  have hBridge1 : q11EdgeS005G028082F01U = N3.frac (24946169243417443032589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (24946169243417443032589 : Int) * (24946169243417443032589 : Int) * (259654837031674863180278301880710348025000000 : Int) = (622311359921226402129726975605711100916042921 : Int) * 16113808892737770805000 * 16113808892737770805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F01U * q11EdgeS005G028082F01U) = N3.frac (622311359921226402129726975605711100916042921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F01U ^ 2) = (q11EdgeS005G028082F01U * q11EdgeS005G028082F01U) := pow_two q11EdgeS005G028082F01U
  have hBridge8 : (q11EdgeS005G028082F01U ^ 2) = N3.frac (622311359921226402129726975605711100916042921) (259654837031674863180278301880710348025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((622311359921226402129726975605711100916042921 : Int) * 10386193481266994527211132075228413921 + (3897365010720307193925025000000000000 : Int) * 259654837031674863180278301880710348025000000) * (259654837031674863180278301880710348025000000 : Int) = (719745485189234081977852600605711100916042921 : Int) * 259654837031674863180278301880710348025000000 * 10386193481266994527211132075228413921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G028082F01U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = N3.frac (719745485189234081977852600605711100916042921) (259654837031674863180278301880710348025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G028082F01LogArgument = N3.frac (719745485189234081977852600605711100916042921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (719745485189234081977852600605711100916042921 : Int) * 259654837031674863180278301880710348025000000 = (719745485189234081977852600605711100916042921 : Int) * 259654837031674863180278301880710348025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G028082F01U ^ 2) + (q11EdgeS005G028082Y ^ 2)) = q11EdgeS005G028082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G028082F01AtanArgument_exact : q11EdgeS005G028082F01U / q11EdgeS005G028082Y = q11EdgeS005G028082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G028082F01U = N3.frac (24946169243417443032589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1974174513745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (24946169243417443032589 : Int) * 3222761778547554161 * (9870872568725000000000 : Int) = (24946169243417443032589 : Int) * 16113808892737770805000 * (1974174513745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F01U / q11EdgeS005G028082Y) = N3.frac (24946169243417443032589) (9870872568725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G028082F01AtanArgument = N3.frac (24946169243417443032589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (24946169243417443032589 : Int) * 9870872568725000000000 = (24946169243417443032589 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082F01U / q11EdgeS005G028082Y) = q11EdgeS005G028082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G028082F01LogK : Int := 2
def q11EdgeS005G028082F01LogDown : Rat := ((190485698979 : Rat) / 274877906944)
def q11EdgeS005G028082F01LogUp : Rat := ((761942795917 : Rat) / 1099511627776)
def q11EdgeS005G028082F01LogY : Rat := ((-84392207965 : Rat) / 465363605923)
theorem q11EdgeS005G028082F01LogK_exact : logRed q11EdgeS005G028082F01LogArgument = q11EdgeS005G028082F01LogK := by
  have hBridge1 : q11EdgeS005G028082F01LogArgument = N3.frac (719745485189234081977852600605711100916042921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (259654837031674863180278301880710348025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-73618758157981058489641160973327413456244519 : Int) * 719745485189234081977852600605711100916042921 + (204066172674384623848278465795787054300862995 : Int) * 259654837031674863180278301880710348025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G028082F01LogArgument.num = (719745485189234081977852600605711100916042921 : Int) ∧ q11EdgeS005G028082F01LogArgument.den = (259654837031674863180278301880710348025000000 : Nat) := N3.canonical hInt2 (-73618758157981058489641160973327413456244519) (204066172674384623848278465795787054300862995) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 719745485189234081977852600605711100916042921 := by decide +kernel
  have hInt6 : (719745485189234081977852600605711100916042921 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 719745485189234081977852600605711100916042921 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 259654837031674863180278301880710348025000000 := by decide +kernel
  have hInt9 : (259654837031674863180278301880710348025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 259654837031674863180278301880710348025000000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1038619348126699452721113207522841392100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (719745485189234081977852600605711100916042921 : Int) * 1 * (1038619348126699452721113207522841392100000000 : Int) = (719745485189234081977852600605711100916042921 : Int) * 259654837031674863180278301880710348025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082F01LogArgument / pow2z (2 : Int)) = N3.frac (719745485189234081977852600605711100916042921) (1038619348126699452721113207522841392100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1038619348126699452721113207522841392100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (719745485189234081977852600605711100916042921 : Int) * 3 ≤ (4 : Int) * 1038619348126699452721113207522841392100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G028082F01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1038619348126699452721113207522841392100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1038619348126699452721113207522841392100000000 ≤ (719745485189234081977852600605711100916042921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G028082F01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 147 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G028082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G028082F01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 719745485189234081977852600605711100916042921 : Int) - (Nat.log2 259654837031674863180278301880710348025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G028082F01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G028082F01LogDown_exact : rdn (q11EdgeS005G028082F01LogArgument / pow2z q11EdgeS005G028082F01LogK) = q11EdgeS005G028082F01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G028082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G028082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F01LogArgument = N3.frac (719745485189234081977852600605711100916042921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1038619348126699452721113207522841392100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (719745485189234081977852600605711100916042921 : Int) * 1 * (1038619348126699452721113207522841392100000000 : Int) = (719745485189234081977852600605711100916042921 : Int) * 259654837031674863180278301880710348025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F01LogArgument / pow2z q11EdgeS005G028082F01LogK) = N3.frac (719745485189234081977852600605711100916042921) (1038619348126699452721113207522841392100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1038619348126699452721113207522841392100000000 : Nat) := by decide +kernel
  have hInt17 : (761942795916 : Int) * 1038619348126699452721113207522841392100000000 ≤ (719745485189234081977852600605711100916042921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (719745485189234081977852600605711100916042921 : Int) * 1099511627776 < ((761942795916 : Int)+1) * 1038619348126699452721113207522841392100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G028082F01LogArgument / pow2z q11EdgeS005G028082F01LogK)) = N3.frac (761942795916) 1099511627776 := root129_rdn_cert (761942795916 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082F01LogDown = N3.frac (190485698979) (274877906944) := by simp only [q11EdgeS005G028082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (761942795916 : Int) * 274877906944 = (190485698979 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G028082F01LogArgument / pow2z q11EdgeS005G028082F01LogK)) = q11EdgeS005G028082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082F01LogUp_exact : rup (q11EdgeS005G028082F01LogArgument / pow2z q11EdgeS005G028082F01LogK) = q11EdgeS005G028082F01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G028082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G028082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G028082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F01LogArgument = N3.frac (719745485189234081977852600605711100916042921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (259654837031674863180278301880710348025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1038619348126699452721113207522841392100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (719745485189234081977852600605711100916042921 : Int) * 1 * (1038619348126699452721113207522841392100000000 : Int) = (719745485189234081977852600605711100916042921 : Int) * 259654837031674863180278301880710348025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F01LogArgument / pow2z q11EdgeS005G028082F01LogK) = N3.frac (719745485189234081977852600605711100916042921) (1038619348126699452721113207522841392100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1038619348126699452721113207522841392100000000 : Nat) := by decide +kernel
  have hInt17 : ((761942795917 : Int)-1) * 1038619348126699452721113207522841392100000000 < (719745485189234081977852600605711100916042921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (719745485189234081977852600605711100916042921 : Int) * 1099511627776 ≤ (761942795917 : Int) * 1038619348126699452721113207522841392100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G028082F01LogArgument / pow2z q11EdgeS005G028082F01LogK)) = N3.frac (761942795917) 1099511627776 := root129_rup_cert (761942795917 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G028082F01LogUp = N3.frac (761942795917) (1099511627776) := by simp only [q11EdgeS005G028082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (761942795917 : Int) * 1099511627776 = (761942795917 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G028082F01LogArgument / pow2z q11EdgeS005G028082F01LogK)) = q11EdgeS005G028082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G028082F01LogY_exact : logCoordinate q11EdgeS005G028082F01LogDown = q11EdgeS005G028082F01LogY := by
  have hBridge1 : q11EdgeS005G028082F01LogDown = N3.frac (190485698979) (274877906944) := by simp only [q11EdgeS005G028082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((190485698979 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-84392207965 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G028082F01LogDown - (1 : Rat)) = N3.frac (-84392207965) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((190485698979 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (465363605923 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G028082F01LogDown + (1 : Rat)) = N3.frac (465363605923) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-84392207965 : Int) * 274877906944 * (465363605923 : Int) = (-84392207965 : Int) * 274877906944 * (465363605923 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G028082F01LogDown - (1 : Rat)) / (q11EdgeS005G028082F01LogDown + (1 : Rat))) = N3.frac (-84392207965) (465363605923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G028082F01LogDown = ((q11EdgeS005G028082F01LogDown - (1 : Rat)) / (q11EdgeS005G028082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G028082F01LogDown = N3.frac (-84392207965) (465363605923) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G028082F01LogY = N3.frac (-84392207965) (465363605923) := by simp only [q11EdgeS005G028082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-84392207965 : Int) * 465363605923 = (-84392207965 : Int) * 465363605923 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G028082F01LogDown = q11EdgeS005G028082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G028082F01LogH0 : Rat := ((333800877096224305209782870052850865106716278988403282618952963844084601689245654222326891152849762288991709816222304732 : Rat) / 330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757)
def q11EdgeS005G028082F01LogH1 : Rat := ((518370048961640793634679895487904606293987987929363594382011722432633593844649585185346952416551 : Rat) / 1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933)
def q11EdgeS005G028082F01LogH2 : Rat := ((7208307008282886462036875333539326455575589833437724201956120504040339552 : Rat) / 35193117123177000601243276905386882229367754679616250600483336615594828385)
def q11EdgeS005G028082F01LogH3 : Rat := ((4765024350209493707107222442939235897007001955359 : Rat) / 32501462107533557712831376712714006768384382601413)
def q11EdgeS005G028082F01LogH4 : Rat := ((2446294545781099932472244 : Rat) / 21439765286048066827510971)
def q11EdgeS005G028082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082F01LogP1 : Rat := ((7122044765207809441225 : Rat) / 216563285717657240681929)
def q11EdgeS005G028082F01LogP2 : Rat := ((50723521637623961511031357638112246729500625 : Rat) / 46899656720827644607260283856730168496947161041)
def q11EdgeS005G028082F01LogP3 : Rat := ((361255191752144788806681202795638424406457539102164983604538265625 : Rat) / 10156743758492640866159675874570528781924315924853174776474267421528089)
def q11EdgeS005G028082F01LogP4 : Rat := ((2572875647322506210180297894651792060676531677400402265129522078367331086478661875390625 : Rat) / 2199577800531473654334018060736732157858851958510389249519451720415942984514450642709588203681)
def q11EdgeS005G028082F01LogP5 : Rat := ((18324135535543909471506080509649477255601487615460285104611444320494760396833931827206585988538761359853515625 : Rat) / 476347795674713615468173244323168973475869715632060632294306653323010457621661047671076694236550456207571074587980649)
def q11EdgeS005G028082F01LogP6 : Rat := ((130505313567878900245746343313143255123143262887001148237352973900637185409182642717929868945326379229447166376321733354883056640625 : Rat) / 103159443775679216648848697763705373951419239735675063482347983837229766249152958941995398433422958655976600330456051407689030057455815991921)
theorem q11EdgeS005G028082F01LogH6_exact : hsum (q11EdgeS005G028082F01LogY ^ 2) 6 0 = q11EdgeS005G028082F01LogH6 := by
  have hBridge1 : q11EdgeS005G028082F01LogY = N3.frac (-84392207965) (465363605923) := by simp only [q11EdgeS005G028082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84392207965 : Int) * (-84392207965 : Int) * (216563285717657240681929 : Int) = (7122044765207809441225 : Int) * 465363605923 * 465363605923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) = N3.frac (7122044765207809441225) (216563285717657240681929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F01LogY ^ 2) = (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) := pow_two q11EdgeS005G028082F01LogY
  have hBridge8 : (q11EdgeS005G028082F01LogY ^ 2) = N3.frac (7122044765207809441225) (216563285717657240681929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G028082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G028082F01LogH5_exact : hsum (q11EdgeS005G028082F01LogY ^ 2) 5 1 = q11EdgeS005G028082F01LogH5 := by
  have hBridge1 : q11EdgeS005G028082F01LogY = N3.frac (-84392207965) (465363605923) := by simp only [q11EdgeS005G028082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84392207965 : Int) * (-84392207965 : Int) * (216563285717657240681929 : Int) = (7122044765207809441225 : Int) * 465363605923 * 465363605923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) = N3.frac (7122044765207809441225) (216563285717657240681929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F01LogY ^ 2) = (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) := pow_two q11EdgeS005G028082F01LogY
  have hBridge8 : (q11EdgeS005G028082F01LogY ^ 2) = N3.frac (7122044765207809441225) (216563285717657240681929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7122044765207809441225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 216563285717657240681929 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH6)) = q11EdgeS005G028082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F01LogY ^ 2) 5 0 q11EdgeS005G028082F01LogH6 q11EdgeS005G028082F01LogH5 q11EdgeS005G028082F01LogH6_exact hBridge32
theorem q11EdgeS005G028082F01LogH4_exact : hsum (q11EdgeS005G028082F01LogY ^ 2) 4 2 = q11EdgeS005G028082F01LogH4 := by
  have hBridge1 : q11EdgeS005G028082F01LogY = N3.frac (-84392207965) (465363605923) := by simp only [q11EdgeS005G028082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84392207965 : Int) * (-84392207965 : Int) * (216563285717657240681929 : Int) = (7122044765207809441225 : Int) * 465363605923 * 465363605923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) = N3.frac (7122044765207809441225) (216563285717657240681929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F01LogY ^ 2) = (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) := pow_two q11EdgeS005G028082F01LogY
  have hBridge8 : (q11EdgeS005G028082F01LogY ^ 2) = N3.frac (7122044765207809441225) (216563285717657240681929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F01LogH4 = N3.frac (2446294545781099932472244) (21439765286048066827510971) := by simp only [q11EdgeS005G028082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2382196142894229647501219 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7122044765207809441225 : Int) * (1 : Int) * (2382196142894229647501219 : Int) = (7122044765207809441225 : Int) * 216563285717657240681929 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH5) = N3.frac (7122044765207809441225) (2382196142894229647501219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2382196142894229647501219 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (21439765286048066827510971 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2382196142894229647501219 + (7122044765207809441225 : Int) * 9) * (21439765286048066827510971 : Int) = (2446294545781099932472244 : Int) * 9 * 2382196142894229647501219 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH5)) = N3.frac (2446294545781099932472244) (21439765286048066827510971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21439765286048066827510971 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21439765286048066827510971 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2446294545781099932472244 : Int) * 21439765286048066827510971 = (2446294545781099932472244 : Int) * 21439765286048066827510971 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH5)) = q11EdgeS005G028082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F01LogY ^ 2) 4 1 q11EdgeS005G028082F01LogH5 q11EdgeS005G028082F01LogH4 q11EdgeS005G028082F01LogH5_exact hBridge32
theorem q11EdgeS005G028082F01LogH3_exact : hsum (q11EdgeS005G028082F01LogY ^ 2) 3 3 = q11EdgeS005G028082F01LogH3 := by
  have hBridge1 : q11EdgeS005G028082F01LogY = N3.frac (-84392207965) (465363605923) := by simp only [q11EdgeS005G028082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84392207965 : Int) * (-84392207965 : Int) * (216563285717657240681929 : Int) = (7122044765207809441225 : Int) * 465363605923 * 465363605923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) = N3.frac (7122044765207809441225) (216563285717657240681929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F01LogY ^ 2) = (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) := pow_two q11EdgeS005G028082F01LogY
  have hBridge8 : (q11EdgeS005G028082F01LogY ^ 2) = N3.frac (7122044765207809441225) (216563285717657240681929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F01LogH3 = N3.frac (4765024350209493707107222442939235897007001955359) (32501462107533557712831376712714006768384382601413) := by simp only [q11EdgeS005G028082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F01LogH4 = N3.frac (2446294545781099932472244) (21439765286048066827510971) := by simp only [q11EdgeS005G028082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21439765286048066827510971 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4643066015361936816118768101816286681197768943059 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7122044765207809441225 : Int) * (2446294545781099932472244 : Int) * (4643066015361936816118768101816286681197768943059 : Int) = (17422619263936698712636334446135602258461858900 : Int) * 216563285717657240681929 * 21439765286048066827510971 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH4) = N3.frac (17422619263936698712636334446135602258461858900) (4643066015361936816118768101816286681197768943059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4643066015361936816118768101816286681197768943059 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (32501462107533557712831376712714006768384382601413 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4643066015361936816118768101816286681197768943059 + (17422619263936698712636334446135602258461858900 : Int) * 7) * (32501462107533557712831376712714006768384382601413 : Int) = (4765024350209493707107222442939235897007001955359 : Int) * 7 * 4643066015361936816118768101816286681197768943059 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH4)) = N3.frac (4765024350209493707107222442939235897007001955359) (32501462107533557712831376712714006768384382601413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32501462107533557712831376712714006768384382601413 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32501462107533557712831376712714006768384382601413 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4765024350209493707107222442939235897007001955359 : Int) * 32501462107533557712831376712714006768384382601413 = (4765024350209493707107222442939235897007001955359 : Int) * 32501462107533557712831376712714006768384382601413 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH4)) = q11EdgeS005G028082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F01LogY ^ 2) 3 2 q11EdgeS005G028082F01LogH4 q11EdgeS005G028082F01LogH3 q11EdgeS005G028082F01LogH4_exact hBridge32
theorem q11EdgeS005G028082F01LogH2_exact : hsum (q11EdgeS005G028082F01LogY ^ 2) 2 4 = q11EdgeS005G028082F01LogH2 := by
  have hBridge1 : q11EdgeS005G028082F01LogY = N3.frac (-84392207965) (465363605923) := by simp only [q11EdgeS005G028082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84392207965 : Int) * (-84392207965 : Int) * (216563285717657240681929 : Int) = (7122044765207809441225 : Int) * 465363605923 * 465363605923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) = N3.frac (7122044765207809441225) (216563285717657240681929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F01LogY ^ 2) = (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) := pow_two q11EdgeS005G028082F01LogY
  have hBridge8 : (q11EdgeS005G028082F01LogY ^ 2) = N3.frac (7122044765207809441225) (216563285717657240681929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F01LogH2 = N3.frac (7208307008282886462036875333539326455575589833437724201956120504040339552) (35193117123177000601243276905386882229367754679616250600483336615594828385) := by simp only [q11EdgeS005G028082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F01LogH3 = N3.frac (4765024350209493707107222442939235897007001955359) (32501462107533557712831376712714006768384382601413) := by simp only [q11EdgeS005G028082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32501462107533557712831376712714006768384382601413 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7038623424635400120248655381077376445873550935923250120096667323118965677 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7122044765207809441225 : Int) * (4765024350209493707107222442939235897007001955359 : Int) * (7038623424635400120248655381077376445873550935923250120096667323118965677 : Int) = (33936716729497268357643990492390001940407779502894816371890636184274775 : Int) * 216563285717657240681929 * 32501462107533557712831376712714006768384382601413 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH3) = N3.frac (33936716729497268357643990492390001940407779502894816371890636184274775) (7038623424635400120248655381077376445873550935923250120096667323118965677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7038623424635400120248655381077376445873550935923250120096667323118965677 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35193117123177000601243276905386882229367754679616250600483336615594828385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 7038623424635400120248655381077376445873550935923250120096667323118965677 + (33936716729497268357643990492390001940407779502894816371890636184274775 : Int) * 5) * (35193117123177000601243276905386882229367754679616250600483336615594828385 : Int) = (7208307008282886462036875333539326455575589833437724201956120504040339552 : Int) * 5 * 7038623424635400120248655381077376445873550935923250120096667323118965677 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH3)) = N3.frac (7208307008282886462036875333539326455575589833437724201956120504040339552) (35193117123177000601243276905386882229367754679616250600483336615594828385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35193117123177000601243276905386882229367754679616250600483336615594828385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35193117123177000601243276905386882229367754679616250600483336615594828385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7208307008282886462036875333539326455575589833437724201956120504040339552 : Int) * 35193117123177000601243276905386882229367754679616250600483336615594828385 = (7208307008282886462036875333539326455575589833437724201956120504040339552 : Int) * 35193117123177000601243276905386882229367754679616250600483336615594828385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH3)) = q11EdgeS005G028082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F01LogY ^ 2) 2 3 q11EdgeS005G028082F01LogH3 q11EdgeS005G028082F01LogH2 q11EdgeS005G028082F01LogH3_exact hBridge32
theorem q11EdgeS005G028082F01LogH1_exact : hsum (q11EdgeS005G028082F01LogY ^ 2) 1 5 = q11EdgeS005G028082F01LogH1 := by
  have hBridge1 : q11EdgeS005G028082F01LogY = N3.frac (-84392207965) (465363605923) := by simp only [q11EdgeS005G028082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84392207965 : Int) * (-84392207965 : Int) * (216563285717657240681929 : Int) = (7122044765207809441225 : Int) * 465363605923 * 465363605923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) = N3.frac (7122044765207809441225) (216563285717657240681929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F01LogY ^ 2) = (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) := pow_two q11EdgeS005G028082F01LogY
  have hBridge8 : (q11EdgeS005G028082F01LogY ^ 2) = N3.frac (7122044765207809441225) (216563285717657240681929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F01LogH1 = N3.frac (518370048961640793634679895487904606293987987929363594382011722432633593844649585185346952416551) (1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933) := by simp only [q11EdgeS005G028082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F01LogH2 = N3.frac (7208307008282886462036875333539326455575589833437724201956120504040339552) (35193117123177000601243276905386882229367754679616250600483336615594828385) := by simp only [q11EdgeS005G028082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35193117123177000601243276905386882229367754679616250600483336615594828385 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7122044765207809441225 : Int) * (7208307008282886462036875333539326455575589833437724201956120504040339552 : Int) * (1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933 : Int) = (10267577038870379483521723457719477828593185513463677743018375016550764421811486719432077366240 : Int) * 216563285717657240681929 * 35193117123177000601243276905386882229367754679616250600483336615594828385 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH2) = N3.frac (10267577038870379483521723457719477828593185513463677743018375016550764421811486719432077366240) (1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933 + (10267577038870379483521723457719477828593185513463677743018375016550764421811486719432077366240 : Int) * 3) * (1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933 : Int) = (518370048961640793634679895487904606293987987929363594382011722432633593844649585185346952416551 : Int) * 3 * 1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH2)) = N3.frac (518370048961640793634679895487904606293987987929363594382011722432633593844649585185346952416551) (1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (518370048961640793634679895487904606293987987929363594382011722432633593844649585185346952416551 : Int) * 1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933 = (518370048961640793634679895487904606293987987929363594382011722432633593844649585185346952416551 : Int) * 1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH2)) = q11EdgeS005G028082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F01LogY ^ 2) 1 4 q11EdgeS005G028082F01LogH2 q11EdgeS005G028082F01LogH1 q11EdgeS005G028082F01LogH2_exact hBridge32
theorem q11EdgeS005G028082F01LogH0_exact : hsum (q11EdgeS005G028082F01LogY ^ 2) 0 6 = q11EdgeS005G028082F01LogH0 := by
  have hBridge1 : q11EdgeS005G028082F01LogY = N3.frac (-84392207965) (465363605923) := by simp only [q11EdgeS005G028082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-84392207965 : Int) * (-84392207965 : Int) * (216563285717657240681929 : Int) = (7122044765207809441225 : Int) * 465363605923 * 465363605923 := by decide +kernel
  have hBridge6 : (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) = N3.frac (7122044765207809441225) (216563285717657240681929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F01LogY ^ 2) = (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) := pow_two q11EdgeS005G028082F01LogY
  have hBridge8 : (q11EdgeS005G028082F01LogY ^ 2) = N3.frac (7122044765207809441225) (216563285717657240681929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G028082F01LogH0 = N3.frac (333800877096224305209782870052850865106716278988403282618952963844084601689245654222326891152849762288991709816222304732) (330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757) := by simp only [q11EdgeS005G028082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G028082F01LogH1 = N3.frac (518370048961640793634679895487904606293987987929363594382011722432633593844649585185346952416551) (1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933) := by simp only [q11EdgeS005G028082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7122044765207809441225 : Int) * (518370048961640793634679895487904606293987987929363594382011722432633593844649585185346952416551 : Int) * (330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757 : Int) = (3691854693647769690338811736894766487938566055385264438998453091238354557434548186270742046920296137144955126751714975 : Int) * 216563285717657240681929 * 1524307415768311242453474516090555385396184407247699749916980042248248488268514295397744625150933 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH1) = N3.frac (3691854693647769690338811736894766487938566055385264438998453091238354557434548186270742046920296137144955126751714975) (330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757 + (3691854693647769690338811736894766487938566055385264438998453091238354557434548186270742046920296137144955126751714975 : Int) * 1) * (330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757 : Int) = (333800877096224305209782870052850865106716278988403282618952963844084601689245654222326891152849762288991709816222304732 : Int) * 1 * 330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH1)) = N3.frac (333800877096224305209782870052850865106716278988403282618952963844084601689245654222326891152849762288991709816222304732) (330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (333800877096224305209782870052850865106716278988403282618952963844084601689245654222326891152849762288991709816222304732 : Int) * 330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757 = (333800877096224305209782870052850865106716278988403282618952963844084601689245654222326891152849762288991709816222304732 : Int) * 330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G028082F01LogY ^ 2) * q11EdgeS005G028082F01LogH1)) = q11EdgeS005G028082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G028082F01LogY ^ 2) 0 5 q11EdgeS005G028082F01LogH1 q11EdgeS005G028082F01LogH0 q11EdgeS005G028082F01LogH1_exact hBridge32
theorem q11EdgeS005G028082F01LogP0_exact : (q11EdgeS005G028082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G028082F01LogP0 := by
  have hBridge1 : q11EdgeS005G028082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G028082F01LogP1_exact : (q11EdgeS005G028082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G028082F01LogP1 := by
  have hBridge1 : q11EdgeS005G028082F01LogP1 = N3.frac (7122044765207809441225) (216563285717657240681929) := by simp only [q11EdgeS005G028082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F01LogY = N3.frac (-84392207965) (465363605923) := by simp only [q11EdgeS005G028082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84392207965 : Int) * (-84392207965 : Int) * (216563285717657240681929 : Int) = (7122044765207809441225 : Int) * 465363605923 * 465363605923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) = N3.frac (7122044765207809441225) (216563285717657240681929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F01LogY ^ 2) = (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) := pow_two q11EdgeS005G028082F01LogY
  have hBridge10 : (q11EdgeS005G028082F01LogY ^ 2) = N3.frac (7122044765207809441225) (216563285717657240681929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7122044765207809441225 : Int) * (216563285717657240681929 : Int) = (7122044765207809441225 : Int) * 1 * 216563285717657240681929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F01LogP0 * (q11EdgeS005G028082F01LogY ^ 2)) = N3.frac (7122044765207809441225) (216563285717657240681929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7122044765207809441225 : Int) * 216563285717657240681929 = (7122044765207809441225 : Int) * 216563285717657240681929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F01LogP0 * (q11EdgeS005G028082F01LogY ^ 2)) = q11EdgeS005G028082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F01LogY ^ 2) 0 q11EdgeS005G028082F01LogP0 q11EdgeS005G028082F01LogP1 q11EdgeS005G028082F01LogP0_exact hBridge19
theorem q11EdgeS005G028082F01LogP2_exact : (q11EdgeS005G028082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G028082F01LogP2 := by
  have hBridge1 : q11EdgeS005G028082F01LogP2 = N3.frac (50723521637623961511031357638112246729500625) (46899656720827644607260283856730168496947161041) := by simp only [q11EdgeS005G028082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F01LogP1 = N3.frac (7122044765207809441225) (216563285717657240681929) := by simp only [q11EdgeS005G028082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F01LogY = N3.frac (-84392207965) (465363605923) := by simp only [q11EdgeS005G028082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84392207965 : Int) * (-84392207965 : Int) * (216563285717657240681929 : Int) = (7122044765207809441225 : Int) * 465363605923 * 465363605923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) = N3.frac (7122044765207809441225) (216563285717657240681929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F01LogY ^ 2) = (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) := pow_two q11EdgeS005G028082F01LogY
  have hBridge10 : (q11EdgeS005G028082F01LogY ^ 2) = N3.frac (7122044765207809441225) (216563285717657240681929) := hBridge9.trans hBridge8
  have hInt11 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (46899656720827644607260283856730168496947161041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7122044765207809441225 : Int) * (7122044765207809441225 : Int) * (46899656720827644607260283856730168496947161041 : Int) = (50723521637623961511031357638112246729500625 : Int) * 216563285717657240681929 * 216563285717657240681929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F01LogP1 * (q11EdgeS005G028082F01LogY ^ 2)) = N3.frac (50723521637623961511031357638112246729500625) (46899656720827644607260283856730168496947161041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46899656720827644607260283856730168496947161041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (46899656720827644607260283856730168496947161041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50723521637623961511031357638112246729500625 : Int) * 46899656720827644607260283856730168496947161041 = (50723521637623961511031357638112246729500625 : Int) * 46899656720827644607260283856730168496947161041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F01LogP1 * (q11EdgeS005G028082F01LogY ^ 2)) = q11EdgeS005G028082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F01LogY ^ 2) 1 q11EdgeS005G028082F01LogP1 q11EdgeS005G028082F01LogP2 q11EdgeS005G028082F01LogP1_exact hBridge19
theorem q11EdgeS005G028082F01LogP3_exact : (q11EdgeS005G028082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G028082F01LogP3 := by
  have hBridge1 : q11EdgeS005G028082F01LogP3 = N3.frac (361255191752144788806681202795638424406457539102164983604538265625) (10156743758492640866159675874570528781924315924853174776474267421528089) := by simp only [q11EdgeS005G028082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F01LogP2 = N3.frac (50723521637623961511031357638112246729500625) (46899656720827644607260283856730168496947161041) := by simp only [q11EdgeS005G028082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F01LogY = N3.frac (-84392207965) (465363605923) := by simp only [q11EdgeS005G028082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84392207965 : Int) * (-84392207965 : Int) * (216563285717657240681929 : Int) = (7122044765207809441225 : Int) * 465363605923 * 465363605923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) = N3.frac (7122044765207809441225) (216563285717657240681929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F01LogY ^ 2) = (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) := pow_two q11EdgeS005G028082F01LogY
  have hBridge10 : (q11EdgeS005G028082F01LogY ^ 2) = N3.frac (7122044765207809441225) (216563285717657240681929) := hBridge9.trans hBridge8
  have hInt11 : (46899656720827644607260283856730168496947161041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10156743758492640866159675874570528781924315924853174776474267421528089 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (50723521637623961511031357638112246729500625 : Int) * (7122044765207809441225 : Int) * (10156743758492640866159675874570528781924315924853174776474267421528089 : Int) = (361255191752144788806681202795638424406457539102164983604538265625 : Int) * 46899656720827644607260283856730168496947161041 * 216563285717657240681929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F01LogP2 * (q11EdgeS005G028082F01LogY ^ 2)) = N3.frac (361255191752144788806681202795638424406457539102164983604538265625) (10156743758492640866159675874570528781924315924853174776474267421528089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10156743758492640866159675874570528781924315924853174776474267421528089 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10156743758492640866159675874570528781924315924853174776474267421528089 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (361255191752144788806681202795638424406457539102164983604538265625 : Int) * 10156743758492640866159675874570528781924315924853174776474267421528089 = (361255191752144788806681202795638424406457539102164983604538265625 : Int) * 10156743758492640866159675874570528781924315924853174776474267421528089 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F01LogP2 * (q11EdgeS005G028082F01LogY ^ 2)) = q11EdgeS005G028082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F01LogY ^ 2) 2 q11EdgeS005G028082F01LogP2 q11EdgeS005G028082F01LogP3 q11EdgeS005G028082F01LogP2_exact hBridge19
theorem q11EdgeS005G028082F01LogP4_exact : (q11EdgeS005G028082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G028082F01LogP4 := by
  have hBridge1 : q11EdgeS005G028082F01LogP4 = N3.frac (2572875647322506210180297894651792060676531677400402265129522078367331086478661875390625) (2199577800531473654334018060736732157858851958510389249519451720415942984514450642709588203681) := by simp only [q11EdgeS005G028082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F01LogP3 = N3.frac (361255191752144788806681202795638424406457539102164983604538265625) (10156743758492640866159675874570528781924315924853174776474267421528089) := by simp only [q11EdgeS005G028082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F01LogY = N3.frac (-84392207965) (465363605923) := by simp only [q11EdgeS005G028082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84392207965 : Int) * (-84392207965 : Int) * (216563285717657240681929 : Int) = (7122044765207809441225 : Int) * 465363605923 * 465363605923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) = N3.frac (7122044765207809441225) (216563285717657240681929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F01LogY ^ 2) = (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) := pow_two q11EdgeS005G028082F01LogY
  have hBridge10 : (q11EdgeS005G028082F01LogY ^ 2) = N3.frac (7122044765207809441225) (216563285717657240681929) := hBridge9.trans hBridge8
  have hInt11 : (10156743758492640866159675874570528781924315924853174776474267421528089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2199577800531473654334018060736732157858851958510389249519451720415942984514450642709588203681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (361255191752144788806681202795638424406457539102164983604538265625 : Int) * (7122044765207809441225 : Int) * (2199577800531473654334018060736732157858851958510389249519451720415942984514450642709588203681 : Int) = (2572875647322506210180297894651792060676531677400402265129522078367331086478661875390625 : Int) * 10156743758492640866159675874570528781924315924853174776474267421528089 * 216563285717657240681929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F01LogP3 * (q11EdgeS005G028082F01LogY ^ 2)) = N3.frac (2572875647322506210180297894651792060676531677400402265129522078367331086478661875390625) (2199577800531473654334018060736732157858851958510389249519451720415942984514450642709588203681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2199577800531473654334018060736732157858851958510389249519451720415942984514450642709588203681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2199577800531473654334018060736732157858851958510389249519451720415942984514450642709588203681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2572875647322506210180297894651792060676531677400402265129522078367331086478661875390625 : Int) * 2199577800531473654334018060736732157858851958510389249519451720415942984514450642709588203681 = (2572875647322506210180297894651792060676531677400402265129522078367331086478661875390625 : Int) * 2199577800531473654334018060736732157858851958510389249519451720415942984514450642709588203681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F01LogP3 * (q11EdgeS005G028082F01LogY ^ 2)) = q11EdgeS005G028082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F01LogY ^ 2) 3 q11EdgeS005G028082F01LogP3 q11EdgeS005G028082F01LogP4 q11EdgeS005G028082F01LogP3_exact hBridge19
theorem q11EdgeS005G028082F01LogP5_exact : (q11EdgeS005G028082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G028082F01LogP5 := by
  have hBridge1 : q11EdgeS005G028082F01LogP5 = N3.frac (18324135535543909471506080509649477255601487615460285104611444320494760396833931827206585988538761359853515625) (476347795674713615468173244323168973475869715632060632294306653323010457621661047671076694236550456207571074587980649) := by simp only [q11EdgeS005G028082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F01LogP4 = N3.frac (2572875647322506210180297894651792060676531677400402265129522078367331086478661875390625) (2199577800531473654334018060736732157858851958510389249519451720415942984514450642709588203681) := by simp only [q11EdgeS005G028082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F01LogY = N3.frac (-84392207965) (465363605923) := by simp only [q11EdgeS005G028082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84392207965 : Int) * (-84392207965 : Int) * (216563285717657240681929 : Int) = (7122044765207809441225 : Int) * 465363605923 * 465363605923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) = N3.frac (7122044765207809441225) (216563285717657240681929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F01LogY ^ 2) = (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) := pow_two q11EdgeS005G028082F01LogY
  have hBridge10 : (q11EdgeS005G028082F01LogY ^ 2) = N3.frac (7122044765207809441225) (216563285717657240681929) := hBridge9.trans hBridge8
  have hInt11 : (2199577800531473654334018060736732157858851958510389249519451720415942984514450642709588203681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (476347795674713615468173244323168973475869715632060632294306653323010457621661047671076694236550456207571074587980649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2572875647322506210180297894651792060676531677400402265129522078367331086478661875390625 : Int) * (7122044765207809441225 : Int) * (476347795674713615468173244323168973475869715632060632294306653323010457621661047671076694236550456207571074587980649 : Int) = (18324135535543909471506080509649477255601487615460285104611444320494760396833931827206585988538761359853515625 : Int) * 2199577800531473654334018060736732157858851958510389249519451720415942984514450642709588203681 * 216563285717657240681929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F01LogP4 * (q11EdgeS005G028082F01LogY ^ 2)) = N3.frac (18324135535543909471506080509649477255601487615460285104611444320494760396833931827206585988538761359853515625) (476347795674713615468173244323168973475869715632060632294306653323010457621661047671076694236550456207571074587980649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (476347795674713615468173244323168973475869715632060632294306653323010457621661047671076694236550456207571074587980649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (476347795674713615468173244323168973475869715632060632294306653323010457621661047671076694236550456207571074587980649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18324135535543909471506080509649477255601487615460285104611444320494760396833931827206585988538761359853515625 : Int) * 476347795674713615468173244323168973475869715632060632294306653323010457621661047671076694236550456207571074587980649 = (18324135535543909471506080509649477255601487615460285104611444320494760396833931827206585988538761359853515625 : Int) * 476347795674713615468173244323168973475869715632060632294306653323010457621661047671076694236550456207571074587980649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F01LogP4 * (q11EdgeS005G028082F01LogY ^ 2)) = q11EdgeS005G028082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F01LogY ^ 2) 4 q11EdgeS005G028082F01LogP4 q11EdgeS005G028082F01LogP5 q11EdgeS005G028082F01LogP4_exact hBridge19
theorem q11EdgeS005G028082F01LogP6_exact : (q11EdgeS005G028082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G028082F01LogP6 := by
  have hBridge1 : q11EdgeS005G028082F01LogP6 = N3.frac (130505313567878900245746343313143255123143262887001148237352973900637185409182642717929868945326379229447166376321733354883056640625) (103159443775679216648848697763705373951419239735675063482347983837229766249152958941995398433422958655976600330456051407689030057455815991921) := by simp only [q11EdgeS005G028082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G028082F01LogP5 = N3.frac (18324135535543909471506080509649477255601487615460285104611444320494760396833931827206585988538761359853515625) (476347795674713615468173244323168973475869715632060632294306653323010457621661047671076694236550456207571074587980649) := by simp only [q11EdgeS005G028082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F01LogY = N3.frac (-84392207965) (465363605923) := by simp only [q11EdgeS005G028082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-84392207965 : Int) * (-84392207965 : Int) * (216563285717657240681929 : Int) = (7122044765207809441225 : Int) * 465363605923 * 465363605923 := by decide +kernel
  have hBridge8 : (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) = N3.frac (7122044765207809441225) (216563285717657240681929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F01LogY ^ 2) = (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) := pow_two q11EdgeS005G028082F01LogY
  have hBridge10 : (q11EdgeS005G028082F01LogY ^ 2) = N3.frac (7122044765207809441225) (216563285717657240681929) := hBridge9.trans hBridge8
  have hInt11 : (476347795674713615468173244323168973475869715632060632294306653323010457621661047671076694236550456207571074587980649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (103159443775679216648848697763705373951419239735675063482347983837229766249152958941995398433422958655976600330456051407689030057455815991921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18324135535543909471506080509649477255601487615460285104611444320494760396833931827206585988538761359853515625 : Int) * (7122044765207809441225 : Int) * (103159443775679216648848697763705373951419239735675063482347983837229766249152958941995398433422958655976600330456051407689030057455815991921 : Int) = (130505313567878900245746343313143255123143262887001148237352973900637185409182642717929868945326379229447166376321733354883056640625 : Int) * 476347795674713615468173244323168973475869715632060632294306653323010457621661047671076694236550456207571074587980649 * 216563285717657240681929 := by decide +kernel
  have hBridge15 : (q11EdgeS005G028082F01LogP5 * (q11EdgeS005G028082F01LogY ^ 2)) = N3.frac (130505313567878900245746343313143255123143262887001148237352973900637185409182642717929868945326379229447166376321733354883056640625) (103159443775679216648848697763705373951419239735675063482347983837229766249152958941995398433422958655976600330456051407689030057455815991921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (103159443775679216648848697763705373951419239735675063482347983837229766249152958941995398433422958655976600330456051407689030057455815991921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (103159443775679216648848697763705373951419239735675063482347983837229766249152958941995398433422958655976600330456051407689030057455815991921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (130505313567878900245746343313143255123143262887001148237352973900637185409182642717929868945326379229447166376321733354883056640625 : Int) * 103159443775679216648848697763705373951419239735675063482347983837229766249152958941995398433422958655976600330456051407689030057455815991921 = (130505313567878900245746343313143255123143262887001148237352973900637185409182642717929868945326379229447166376321733354883056640625 : Int) * 103159443775679216648848697763705373951419239735675063482347983837229766249152958941995398433422958655976600330456051407689030057455815991921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G028082F01LogP5 * (q11EdgeS005G028082F01LogY ^ 2)) = q11EdgeS005G028082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F01LogY ^ 2) 5 q11EdgeS005G028082F01LogP5 q11EdgeS005G028082F01LogP6 q11EdgeS005G028082F01LogP5_exact hBridge19
def q11EdgeS005G028082F01LogPositive : QI := ⟨((140125123205 : Rat) / 137438953472), ((560500493343 : Rat) / 549755813888)⟩
theorem q11EdgeS005G028082F01LogPositive_exact : logPos q11EdgeS005G028082F01LogArgument q11EdgeS005G028082F01LogK = q11EdgeS005G028082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G028082F01LogArgument q11EdgeS005G028082F01LogK q11EdgeS005G028082F01LogDown q11EdgeS005G028082F01LogUp q11EdgeS005G028082F01LogY q11EdgeS005G028082F01LogH0 q11EdgeS005G028082F01LogP6 q11EdgeS005G028082F01LogPositive
    q11EdgeS005G028082F01LogDown_exact q11EdgeS005G028082F01LogUp_exact q11EdgeS005G028082F01LogY_exact q11EdgeS005G028082F01LogH0_exact q11EdgeS005G028082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F01LogDown = N3.frac (190485698979) (274877906944) := by simp only [q11EdgeS005G028082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082F01LogUp = N3.frac (761942795917) (1099511627776) := by simp only [q11EdgeS005G028082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082F01LogY = N3.frac (-84392207965) (465363605923) := by simp only [q11EdgeS005G028082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G028082F01LogH0 = N3.frac (333800877096224305209782870052850865106716278988403282618952963844084601689245654222326891152849762288991709816222304732) (330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757) := by simp only [q11EdgeS005G028082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082F01LogP6 = N3.frac (130505313567878900245746343313143255123143262887001148237352973900637185409182642717929868945326379229447166376321733354883056640625) (103159443775679216648848697763705373951419239735675063482347983837229766249152958941995398433422958655976600330456051407689030057455815991921) := by simp only [q11EdgeS005G028082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (190485698979 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G028082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (465363605923 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-84392207965 : Int) * 1 < (0 : Int) * 465363605923 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G028082F01LogY) = N3.frac (84392207965) (465363605923) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-84392207965) (465363605923))
  have hInt18 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (153620725012979405535317176858190424900597396209296217507354800640053807000857612586638000401632688868921780427997243769174948330711 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-84392207965 : Int) * (333800877096224305209782870052850865106716278988403282618952963844084601689245654222326891152849762288991709816222304732 : Int) * (153620725012979405535317176858190424900597396209296217507354800640053807000857612586638000401632688868921780427997243769174948330711 : Int) = (-28170193038803966881551628921994760749216162134640289650067348375283113540813009555103091344383215741493402804971564671614547590380 : Int) * 465363605923 * 330109022402576535519444058315956098618777712933018018179954510752846247131811106036056149105929466151846754689470589757 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogH0) = N3.frac (-28170193038803966881551628921994760749216162134640289650067348375283113540813009555103091344383215741493402804971564671614547590380) (153620725012979405535317176858190424900597396209296217507354800640053807000857612586638000401632688868921780427997243769174948330711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (153620725012979405535317176858190424900597396209296217507354800640053807000857612586638000401632688868921780427997243769174948330711 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (153620725012979405535317176858190424900597396209296217507354800640053807000857612586638000401632688868921780427997243769174948330711 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-28170193038803966881551628921994760749216162134640289650067348375283113540813009555103091344383215741493402804971564671614547590380 : Int) * (153620725012979405535317176858190424900597396209296217507354800640053807000857612586638000401632688868921780427997243769174948330711 : Int) = (-56340386077607933763103257843989521498432324269280579300134696750566227081626019110206182688766431482986805609943129343229095180760 : Int) * 1 * 153620725012979405535317176858190424900597396209296217507354800640053807000857612586638000401632688868921780427997243769174948330711 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogH0)) = N3.frac (-56340386077607933763103257843989521498432324269280579300134696750566227081626019110206182688766431482986805609943129343229095180760) (153620725012979405535317176858190424900597396209296217507354800640053807000857612586638000401632688868921780427997243769174948330711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (103159443775679216648848697763705373951419239735675063482347983837229766249152958941995398433422958655976600330456051407689030057455815991921 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (48006650740461058188236166057760719015805612426912952926777395217182166316776223417632145611850813283960616364891621482158427195787970401248725595748083 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (84392207965 : Int) * (130505313567878900245746343313143255123143262887001148237352973900637185409182642717929868945326379229447166376321733354883056640625 : Int) * (48006650740461058188236166057760719015805612426912952926777395217182166316776223417632145611850813283960616364891621482158427195787970401248725595748083 : Int) = (11013631563157972293474515011521072704189357926048467197240485354533790597064005204919830334319179010731961716810499173034568064270499267578125 : Int) * 465363605923 * 103159443775679216648848697763705373951419239735675063482347983837229766249152958941995398433422958655976600330456051407689030057455815991921 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G028082F01LogY) * q11EdgeS005G028082F01LogP6) = N3.frac (11013631563157972293474515011521072704189357926048467197240485354533790597064005204919830334319179010731961716810499173034568064270499267578125) (48006650740461058188236166057760719015805612426912952926777395217182166316776223417632145611850813283960616364891621482158427195787970401248725595748083) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (465363605923 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-84392207965 : Int) * (-84392207965 : Int) * (216563285717657240681929 : Int) = (7122044765207809441225 : Int) * 465363605923 * 465363605923 := by decide +kernel
  have hBridge37 : (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) = N3.frac (7122044765207809441225) (216563285717657240681929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G028082F01LogY ^ 2) = (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogY) := pow_two q11EdgeS005G028082F01LogY
  have hBridge39 : (q11EdgeS005G028082F01LogY ^ 2) = N3.frac (7122044765207809441225) (216563285717657240681929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 216563285717657240681929 - (7122044765207809441225 : Int) * 1) * (216563285717657240681929 : Int) = (209441240952449431240704 : Int) * 1 * 216563285717657240681929 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G028082F01LogY ^ 2)) = N3.frac (209441240952449431240704) (216563285717657240681929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (48006650740461058188236166057760719015805612426912952926777395217182166316776223417632145611850813283960616364891621482158427195787970401248725595748083 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (216563285717657240681929 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (46427871980856269776589493109428567215571167427911095147112891051227154298136094753534244467149611611555720618653176832981435049032706151364471195435008 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (209441240952449431240704 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (11013631563157972293474515011521072704189357926048467197240485354533790597064005204919830334319179010731961716810499173034568064270499267578125 : Int) * 216563285717657240681929 * (46427871980856269776589493109428567215571167427911095147112891051227154298136094753534244467149611611555720618653176832981435049032706151364471195435008 : Int) = (11013631563157972293474515011521072704189357926048467197240485354533790597064005204919830334319179010731961716810499173034568064270499267578125 : Int) * 48006650740461058188236166057760719015805612426912952926777395217182166316776223417632145611850813283960616364891621482158427195787970401248725595748083 * (209441240952449431240704 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G028082F01LogY) * q11EdgeS005G028082F01LogP6) / ((1 : Rat) - (q11EdgeS005G028082F01LogY ^ 2))) = N3.frac (11013631563157972293474515011521072704189357926048467197240485354533790597064005204919830334319179010731961716810499173034568064270499267578125) (46427871980856269776589493109428567215571167427911095147112891051227154298136094753534244467149611611555720618653176832981435049032706151364471195435008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (46427871980856269776589493109428567215571167427911095147112891051227154298136094753534244467149611611555720618653176832981435049032706151364471195435008 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (23213935990428134888294746554714283607785583713955547573556445525613577149068047376767122233574805805777860309326588416490717524516353075682235597717504 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (11013631563157972293474515011521072704189357926048467197240485354533790597064005204919830334319179010731961716810499173034568064270499267578125 : Int) * (23213935990428134888294746554714283607785583713955547573556445525613577149068047376767122233574805805777860309326588416490717524516353075682235597717504 : Int) = (11013631563157972293474515011521072704189357926048467197240485354533790597064005204919830334319179010731961716810499173034568064270499267578125 : Int) * 1 * 46427871980856269776589493109428567215571167427911095147112891051227154298136094753534244467149611611555720618653176832981435049032706151364471195435008 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G028082F01LogY) * q11EdgeS005G028082F01LogP6) / ((1 : Rat) - (q11EdgeS005G028082F01LogY ^ 2)))) = N3.frac (11013631563157972293474515011521072704189357926048467197240485354533790597064005204919830334319179010731961716810499173034568064270499267578125) (23213935990428134888294746554714283607785583713955547573556445525613577149068047376767122233574805805777860309326588416490717524516353075682235597717504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G028082F01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G028082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G028082F01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G028082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((761942795917 : Int) * 274877906944 - (190485698979 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge71 : (q11EdgeS005G028082F01LogUp - q11EdgeS005G028082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (761942795916 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (190485698979 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 274877906944 * (761942795916 : Int) = (1 : Int) * 1099511627776 * (190485698979 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082F01LogUp - q11EdgeS005G028082F01LogDown) / q11EdgeS005G028082F01LogDown) = N3.frac (1) (761942795916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (153620725012979405535317176858190424900597396209296217507354800640053807000857612586638000401632688868921780427997243769174948330711 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (23213935990428134888294746554714283607785583713955547573556445525613577149068047376767122233574805805777860309326588416490717524516353075682235597717504 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-56340386077607933763103257843989521498432324269280579300134696750566227081626019110206182688766431482986805609943129343229095180760 : Int) * 23213935990428134888294746554714283607785583713955547573556445525613577149068047376767122233574805805777860309326588416490717524516353075682235597717504 - (11013631563157972293474515011521072704189357926048467197240485354533790597064005204919830334319179010731961716810499173034568064270499267578125 : Int) * 153620725012979405535317176858190424900597396209296217507354800640053807000857612586638000401632688868921780427997243769174948330711) * (5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424 : Int) = (-1966666731849867317203086135636416091979107319378409491180691884085742784462523730765962725297895770339814055874674764334072782569336048745205376468822715 : Int) * 153620725012979405535317176858190424900597396209296217507354800640053807000857612586638000401632688868921780427997243769174948330711 * 23213935990428134888294746554714283607785583713955547573556445525613577149068047376767122233574805805777860309326588416490717524516353075682235597717504 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082F01LogY) * q11EdgeS005G028082F01LogP6) / ((1 : Rat) - (q11EdgeS005G028082F01LogY ^ 2))))) = N3.frac (-1966666731849867317203086135636416091979107319378409491180691884085742784462523730765962725297895770339814055874674764334072782569336048745205376468822715) (5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G028082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2557000738996934489820521571225642925929293555223336930032510240753524933545455429092981927850618429725020280577870332817724107820166378251360141312000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1966666731849867317203086135636416091979107319378409491180691884085742784462523730765962725297895770339814055874674764334072782569336048745205376468822715 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424) * (2557000738996934489820521571225642925929293555223336930032510240753524933545455429092981927850618429725020280577870332817724107820166378251360141312000000000000000000000 : Int) = (2606975930302925486362730348129561009676277530326276227987727700674258362132314152898100606439724289061666671623069636767163017141306461071684307611301486654423784685833 : Int) * 5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082F01LogY) * q11EdgeS005G028082F01LogP6) / ((1 : Rat) - (q11EdgeS005G028082F01LogY ^ 2))))) + ((q11EdgeS005G028082F01LogK : Rat) * L2.lo)) = N3.frac (2606975930302925486362730348129561009676277530326276227987727700674258362132314152898100606439724289061666671623069636767163017141306461071684307611301486654423784685833) (2557000738996934489820521571225642925929293555223336930032510240753524933545455429092981927850618429725020280577870332817724107820166378251360141312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (153620725012979405535317176858190424900597396209296217507354800640053807000857612586638000401632688868921780427997243769174948330711 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (23213935990428134888294746554714283607785583713955547573556445525613577149068047376767122233574805805777860309326588416490717524516353075682235597717504 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-56340386077607933763103257843989521498432324269280579300134696750566227081626019110206182688766431482986805609943129343229095180760 : Int) * 23213935990428134888294746554714283607785583713955547573556445525613577149068047376767122233574805805777860309326588416490717524516353075682235597717504 + (11013631563157972293474515011521072704189357926048467197240485354533790597064005204919830334319179010731961716810499173034568064270499267578125 : Int) * 153620725012979405535317176858190424900597396209296217507354800640053807000857612586638000401632688868921780427997243769174948330711) * (5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424 : Int) = (-1966666726761569535024102936051190156656371730042926129346300038960638550667912474922392320624934155884353352916508451167622164627365603052234714847728965 : Int) * 153620725012979405535317176858190424900597396209296217507354800640053807000857612586638000401632688868921780427997243769174948330711 * 23213935990428134888294746554714283607785583713955547573556445525613577149068047376767122233574805805777860309326588416490717524516353075682235597717504 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F01LogY) * q11EdgeS005G028082F01LogP6) / ((1 : Rat) - (q11EdgeS005G028082F01LogY ^ 2))))) = N3.frac (-1966666726761569535024102936051190156656371730042926129346300038960638550667912474922392320624934155884353352916508451167622164627365603052234714847728965) (5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (761942795916 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1966666726761569535024102936051190156656371730042926129346300038960638550667912474922392320624934155884353352916508451167622164627365603052234714847728965 : Int) * 761942795916 + (1 : Int) * 5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424) * (5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424 : Int) = (-1966666726754531711131638341680035931082046653726249757425428768290018907913591077922403208198136841982317648770411786871938526816520310508417183781836101 : Int) * 5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424 * 761942795916 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F01LogY) * q11EdgeS005G028082F01LogP6) / ((1 : Rat) - (q11EdgeS005G028082F01LogY ^ 2))))) + ((q11EdgeS005G028082F01LogUp - q11EdgeS005G028082F01LogDown) / q11EdgeS005G028082F01LogDown)) = N3.frac (-1966666726754531711131638341680035931082046653726249757425428768290018907913591077922403208198136841982317648770411786871938526816520310508417183781836101) (5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G028082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2557000738996934489820521571225642925929293555223336930032510240753524933545455429092981927850618429725020280577870332817724107820166378251360141312000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1966666726754531711131638341680035931082046653726249757425428768290018907913591077922403208198136841982317648770411786871938526816520310508417183781836101 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424) * (2557000738996934489820521571225642925929293555223336930032510240753524933545455429092981927850618429725020280577870332817724107820166378251360141312000000000000000000000 : Int) = (2606975932732570836858151105606347603693045432014107025556077565382000738234721479918933140153364676713855362560195099177328626127076029555612465505108501654273672937207 : Int) * 5362419213788899159196086454138999513398469837923731489491538916416736321434718944033205235955780141134685731454441924209355748163277560482596423072743424 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F01LogY) * q11EdgeS005G028082F01LogP6) / ((1 : Rat) - (q11EdgeS005G028082F01LogY ^ 2))))) + ((q11EdgeS005G028082F01LogUp - q11EdgeS005G028082F01LogDown) / q11EdgeS005G028082F01LogDown)) + ((q11EdgeS005G028082F01LogK : Rat) * L2.hi)) = N3.frac (2606975932732570836858151105606347603693045432014107025556077565382000738234721479918933140153364676713855362560195099177328626127076029555612465505108501654273672937207) (2557000738996934489820521571225642925929293555223336930032510240753524933545455429092981927850618429725020280577870332817724107820166378251360141312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2557000738996934489820521571225642925929293555223336930032510240753524933545455429092981927850618429725020280577870332817724107820166378251360141312000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1121000985640 : Int) * 2557000738996934489820521571225642925929293555223336930032510240753524933545455429092981927850618429725020280577870332817724107820166378251360141312000000000000000000000 ≤ (2606975930302925486362730348129561009676277530326276227987727700674258362132314152898100606439724289061666671623069636767163017141306461071684307611301486654423784685833 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2606975930302925486362730348129561009676277530326276227987727700674258362132314152898100606439724289061666671623069636767163017141306461071684307611301486654423784685833 : Int) * 1099511627776 < ((1121000985640 : Int)+1) * 2557000738996934489820521571225642925929293555223336930032510240753524933545455429092981927850618429725020280577870332817724107820166378251360141312000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082F01LogY) * q11EdgeS005G028082F01LogP6) / ((1 : Rat) - (q11EdgeS005G028082F01LogY ^ 2))))) + ((q11EdgeS005G028082F01LogK : Rat) * L2.lo))) = N3.frac (1121000985640) 1099511627776 := root129_rdn_cert (1121000985640 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2557000738996934489820521571225642925929293555223336930032510240753524933545455429092981927850618429725020280577870332817724107820166378251360141312000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1121000986686 : Int)-1) * 2557000738996934489820521571225642925929293555223336930032510240753524933545455429092981927850618429725020280577870332817724107820166378251360141312000000000000000000000 < (2606975932732570836858151105606347603693045432014107025556077565382000738234721479918933140153364676713855362560195099177328626127076029555612465505108501654273672937207 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2606975932732570836858151105606347603693045432014107025556077565382000738234721479918933140153364676713855362560195099177328626127076029555612465505108501654273672937207 : Int) * 1099511627776 ≤ (1121000986686 : Int) * 2557000738996934489820521571225642925929293555223336930032510240753524933545455429092981927850618429725020280577870332817724107820166378251360141312000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F01LogY) * q11EdgeS005G028082F01LogP6) / ((1 : Rat) - (q11EdgeS005G028082F01LogY ^ 2))))) + ((q11EdgeS005G028082F01LogUp - q11EdgeS005G028082F01LogDown) / q11EdgeS005G028082F01LogDown)) + ((q11EdgeS005G028082F01LogK : Rat) * L2.hi))) = N3.frac (1121000986686) 1099511627776 := root129_rup_cert (1121000986686 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G028082F01LogPositive.lo = N3.frac (140125123205) (137438953472) := by simp only [q11EdgeS005G028082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G028082F01LogPositive.hi = N3.frac (560500493343) (549755813888) := by simp only [q11EdgeS005G028082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1121000985640 : Int) * 137438953472 = (140125123205 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G028082F01LogY) * q11EdgeS005G028082F01LogP6) / ((1 : Rat) - (q11EdgeS005G028082F01LogY ^ 2))))) + ((q11EdgeS005G028082F01LogK : Rat) * L2.lo))) = q11EdgeS005G028082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1121000986686 : Int) * 549755813888 = (560500493343 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G028082F01LogY * q11EdgeS005G028082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G028082F01LogY) * q11EdgeS005G028082F01LogP6) / ((1 : Rat) - (q11EdgeS005G028082F01LogY ^ 2))))) + ((q11EdgeS005G028082F01LogUp - q11EdgeS005G028082F01LogDown) / q11EdgeS005G028082F01LogDown)) + ((q11EdgeS005G028082F01LogK : Rat) * L2.hi))) = q11EdgeS005G028082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G028082F01LogValue : QI := ⟨((140125123205 : Rat) / 137438953472), ((560500493343 : Rat) / 549755813888)⟩
theorem q11EdgeS005G028082F01LogValue_exact : logI q11EdgeS005G028082F01LogArgument = q11EdgeS005G028082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G028082F01LogArgument q11EdgeS005G028082F01LogK q11EdgeS005G028082F01LogPositive q11EdgeS005G028082F01LogValue q11EdgeS005G028082F01LogK_exact q11EdgeS005G028082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F01LogArgument = N3.frac (719745485189234081977852600605711100916042921) (259654837031674863180278301880710348025000000) := by simp only [q11EdgeS005G028082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (259654837031674863180278301880710348025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 259654837031674863180278301880710348025000000 < (719745485189234081977852600605711100916042921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G028082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082F01LogPositive.lo = N3.frac (140125123205) (137438953472) := by simp only [q11EdgeS005G028082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G028082F01LogPositive.hi = N3.frac (560500493343) (549755813888) := by simp only [q11EdgeS005G028082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G028082F01LogValue.lo = N3.frac (140125123205) (137438953472) := by simp only [q11EdgeS005G028082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G028082F01LogValue.hi = N3.frac (560500493343) (549755813888) := by simp only [q11EdgeS005G028082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (140125123205 : Int) * 137438953472 = (140125123205 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G028082F01LogPositive.lo = q11EdgeS005G028082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (560500493343 : Int) * 549755813888 = (560500493343 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G028082F01LogPositive.hi = q11EdgeS005G028082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G028082F01AtanMagnitude : Rat := ((24946169243417443032589 : Rat) / 9870872568725000000000)
def q11EdgeS005G028082F01AtanReduced : Rat := ((9870872568725000000000 : Rat) / 24946169243417443032589)
def q11EdgeS005G028082F01AtanRatio : Rat := ((-5204424105967443032589 : Rat) / 59763211055559886065178)
def q11EdgeS005G028082F01AtanDown : Rat := ((-95749955857 : Rat) / 1099511627776)
def q11EdgeS005G028082F01AtanUp : Rat := ((-5984372241 : Rat) / 68719476736)
def q11EdgeS005G028082F01AtanIndex : Nat := 2
theorem q11EdgeS005G028082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G028082F01AtanArgument = q11EdgeS005G028082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G028082F01AtanArgument = N3.frac (24946169243417443032589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9870872568725000000000 ≤ (24946169243417443032589 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G028082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G028082F01AtanMagnitude = N3.frac (24946169243417443032589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (24946169243417443032589 : Int) * 9870872568725000000000 = (24946169243417443032589 : Int) * 9870872568725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082F01AtanArgument = q11EdgeS005G028082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G028082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G028082F01AtanMagnitude = q11EdgeS005G028082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G028082F01AtanMagnitude = N3.frac (24946169243417443032589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9870872568725000000000 < (24946169243417443032589 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G028082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9870872568725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (24946169243417443032589 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (24946169243417443032589 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9870872568725000000000 * (24946169243417443032589 : Int) = (9870872568725000000000 : Int) * 1 * (24946169243417443032589 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G028082F01AtanMagnitude) = N3.frac (9870872568725000000000) (24946169243417443032589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G028082F01AtanReduced = N3.frac (9870872568725000000000) (24946169243417443032589) := by simp only [q11EdgeS005G028082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (24946169243417443032589 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (24946169243417443032589 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9870872568725000000000 : Int) * 24946169243417443032589 = (9870872568725000000000 : Int) * 24946169243417443032589 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G028082F01AtanMagnitude) = q11EdgeS005G028082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G028082F01AtanIndex_exact : atIdx q11EdgeS005G028082F01AtanReduced = q11EdgeS005G028082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G028082F01AtanReduced = N3.frac (9870872568725000000000) (24946169243417443032589) := by simp only [q11EdgeS005G028082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (24946169243417443032589 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 24946169243417443032589 ≤ (9870872568725000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (24946169243417443032589 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 24946169243417443032589 ≤ (9870872568725000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G028082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (24946169243417443032589 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (9870872568725000000000 : Int) * 8 < (5 : Int) * 24946169243417443032589 := by decide +kernel
  have hBridge37 : q11EdgeS005G028082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G028082F01AtanIndex]
theorem q11EdgeS005G028082F01AtanRatio_exact : (q11EdgeS005G028082F01AtanReduced - (q11EdgeS005G028082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G028082F01AtanReduced * ((q11EdgeS005G028082F01AtanIndex : Rat) / 4)) = q11EdgeS005G028082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G028082F01AtanReduced = N3.frac (9870872568725000000000) (24946169243417443032589) := by simp only [q11EdgeS005G028082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G028082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G028082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G028082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G028082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24946169243417443032589 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49892338486834886065178 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9870872568725000000000 : Int) * 2 - (1 : Int) * 24946169243417443032589) * (49892338486834886065178 : Int) = (-5204424105967443032589 : Int) * 24946169243417443032589 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G028082F01AtanReduced - ((q11EdgeS005G028082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5204424105967443032589) (49892338486834886065178) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24946169243417443032589 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24946169243417443032589 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9870872568725000000000 : Int) * (1 : Int) * (24946169243417443032589 : Int) = (4935436284362500000000 : Int) * 24946169243417443032589 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G028082F01AtanReduced * ((q11EdgeS005G028082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (4935436284362500000000) (24946169243417443032589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (24946169243417443032589 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24946169243417443032589 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 24946169243417443032589 + (4935436284362500000000 : Int) * 1) * (24946169243417443032589 : Int) = (29881605527779943032589 : Int) * 1 * 24946169243417443032589 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G028082F01AtanReduced * ((q11EdgeS005G028082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (29881605527779943032589) (24946169243417443032589) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49892338486834886065178 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (24946169243417443032589 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (59763211055559886065178 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29881605527779943032589 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-5204424105967443032589 : Int) * 24946169243417443032589 * (59763211055559886065178 : Int) = (-5204424105967443032589 : Int) * 49892338486834886065178 * (29881605527779943032589 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G028082F01AtanReduced - ((q11EdgeS005G028082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082F01AtanReduced * ((q11EdgeS005G028082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5204424105967443032589) (59763211055559886065178) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G028082F01AtanRatio = N3.frac (-5204424105967443032589) (59763211055559886065178) := by simp only [q11EdgeS005G028082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (59763211055559886065178 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (59763211055559886065178 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-5204424105967443032589 : Int) * 59763211055559886065178 = (-5204424105967443032589 : Int) * 59763211055559886065178 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G028082F01AtanReduced - ((q11EdgeS005G028082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G028082F01AtanReduced * ((q11EdgeS005G028082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G028082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G028082F01AtanDown_exact : rdn q11EdgeS005G028082F01AtanRatio = q11EdgeS005G028082F01AtanDown := by
  have hBridge1 : q11EdgeS005G028082F01AtanRatio = N3.frac (-5204424105967443032589) (59763211055559886065178) := by simp only [q11EdgeS005G028082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (59763211055559886065178 : Nat) := by decide +kernel
  have hInt3 : (-95749955857 : Int) * 59763211055559886065178 ≤ (-5204424105967443032589 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5204424105967443032589 : Int) * 1099511627776 < ((-95749955857 : Int)+1) * 59763211055559886065178 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G028082F01AtanRatio) = N3.frac (-95749955857) 1099511627776 := root129_rdn_cert (-95749955857 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082F01AtanDown = N3.frac (-95749955857) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-95749955857 : Int) * 1099511627776 = (-95749955857 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G028082F01AtanRatio) = q11EdgeS005G028082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G028082F01AtanUp_exact : rup q11EdgeS005G028082F01AtanRatio = q11EdgeS005G028082F01AtanUp := by
  have hBridge1 : q11EdgeS005G028082F01AtanRatio = N3.frac (-5204424105967443032589) (59763211055559886065178) := by simp only [q11EdgeS005G028082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (59763211055559886065178 : Nat) := by decide +kernel
  have hInt3 : ((-95749955856 : Int)-1) * 59763211055559886065178 < (-5204424105967443032589 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-5204424105967443032589 : Int) * 1099511627776 ≤ (-95749955856 : Int) * 59763211055559886065178 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G028082F01AtanRatio) = N3.frac (-95749955856) 1099511627776 := root129_rup_cert (-95749955856 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G028082F01AtanUp = N3.frac (-5984372241) (68719476736) := by simp only [q11EdgeS005G028082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-95749955856 : Int) * 68719476736 = (-5984372241 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G028082F01AtanRatio) = q11EdgeS005G028082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G028082F01AtanH0 : Rat := ((8924980004710152396672324223047040487067800744367778615376177381813722778402186241895620550488648384043663113467640608124133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G028082F01AtanH1 : Rat := ((2455899883061125066362109224525673202020120515214652119462342748146381108726439438241915580018387643 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G028082F01AtanH2 : Rat := ((1217831327210102547283859543875652588531288936481475782313317774496169890213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G028082F01AtanH3 : Rat := ((143840528159855973224442166555888566915526819120639 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G028082F01AtanH4 : Rat := ((13215671529341363884327895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G028082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G028082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G028082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G028082F01AtanP1 : Rat := ((9168054046617448604449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G028082F01AtanP2 : Rat := ((84053215001698574468812658880444017662593601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G028082F01AtanP3 : Rat := ((770604417927529052833480734035193684107791971944998771887287530849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G028082F01AtanP4 : Rat := ((7064942952121766290044127578425342830391246565220439582830522755052348844900714086147201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G028082F01AtanP5 : Rat := ((64771778821321382886404856183227325381032001566812316895628751357221779785683629704014501742080391620637497249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G028082F01AtanP6 : Rat := ((593831168929425859878923382114018867742479194317533047780440780095215445997374816790314290609322819888355720897138335558115126660801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G028082F01AtanH6_exact : hsum (-q11EdgeS005G028082F01AtanDown ^ 2) 6 0 = q11EdgeS005G028082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G028082F01AtanDown = N3.frac (-95749955857) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95749955857 : Int) * (-95749955857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9168054046617448604449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F01AtanDown ^ 2) = (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) := pow_two q11EdgeS005G028082F01AtanDown
  have hBridge8 : (q11EdgeS005G028082F01AtanDown ^ 2) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F01AtanDown ^ 2)) = N3.frac (-9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G028082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G028082F01AtanH5_exact : hsum (-q11EdgeS005G028082F01AtanDown ^ 2) 5 1 = q11EdgeS005G028082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G028082F01AtanDown = N3.frac (-95749955857) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95749955857 : Int) * (-95749955857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9168054046617448604449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F01AtanDown ^ 2) = (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) := pow_two q11EdgeS005G028082F01AtanDown
  have hBridge8 : (q11EdgeS005G028082F01AtanDown ^ 2) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F01AtanDown ^ 2)) = N3.frac (-9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G028082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-9168054046617448604449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH6)) = q11EdgeS005G028082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F01AtanDown ^ 2) 5 0 q11EdgeS005G028082F01AtanH6 q11EdgeS005G028082F01AtanH5 q11EdgeS005G028082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5a08cdae77b9ae0d : q11EdgeS005G028082F01AtanH4 = N3.frac (13215671529341363884327895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F01AtanH4_exact : hsum (-q11EdgeS005G028082F01AtanDown ^ 2) 4 2 = q11EdgeS005G028082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G028082F01AtanDown = N3.frac (-95749955857) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95749955857 : Int) * (-95749955857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9168054046617448604449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F01AtanDown ^ 2) = (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) := pow_two q11EdgeS005G028082F01AtanDown
  have hBridge8 : (q11EdgeS005G028082F01AtanDown ^ 2) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F01AtanDown ^ 2)) = N3.frac (-9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F01AtanH4 = N3.frac (13215671529341363884327895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a08cdae77b9ae0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G028082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9168054046617448604449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9168054046617448604449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH5) = N3.frac (-9168054046617448604449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9168054046617448604449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13215671529341363884327895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH5)) = N3.frac (13215671529341363884327895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13215671529341363884327895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13215671529341363884327895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH5)) = q11EdgeS005G028082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F01AtanDown ^ 2) 4 1 q11EdgeS005G028082F01AtanH5 q11EdgeS005G028082F01AtanH4 q11EdgeS005G028082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_700b6f60635021a9 : q11EdgeS005G028082F01AtanH3 = N3.frac (143840528159855973224442166555888566915526819120639) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F01AtanH3_exact : hsum (-q11EdgeS005G028082F01AtanDown ^ 2) 3 3 = q11EdgeS005G028082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G028082F01AtanDown = N3.frac (-95749955857) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95749955857 : Int) * (-95749955857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9168054046617448604449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F01AtanDown ^ 2) = (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) := pow_two q11EdgeS005G028082F01AtanDown
  have hBridge8 : (q11EdgeS005G028082F01AtanDown ^ 2) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F01AtanDown ^ 2)) = N3.frac (-9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F01AtanH3 = N3.frac (143840528159855973224442166555888566915526819120639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_700b6f60635021a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F01AtanH4 = N3.frac (13215671529341363884327895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a08cdae77b9ae0d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9168054046617448604449 : Int) * (13215671529341363884327895 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-121161990843345096817518840431921718630071804855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH4) = N3.frac (-121161990843345096817518840431921718630071804855) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-121161990843345096817518840431921718630071804855 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143840528159855973224442166555888566915526819120639 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH4)) = N3.frac (143840528159855973224442166555888566915526819120639) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143840528159855973224442166555888566915526819120639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143840528159855973224442166555888566915526819120639 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH4)) = q11EdgeS005G028082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F01AtanDown ^ 2) 3 2 q11EdgeS005G028082F01AtanH4 q11EdgeS005G028082F01AtanH3 q11EdgeS005G028082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e778aa087482c2c0 : q11EdgeS005G028082F01AtanH2 = N3.frac (1217831327210102547283859543875652588531288936481475782313317774496169890213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F01AtanH2_exact : hsum (-q11EdgeS005G028082F01AtanDown ^ 2) 2 4 = q11EdgeS005G028082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G028082F01AtanDown = N3.frac (-95749955857) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95749955857 : Int) * (-95749955857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9168054046617448604449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F01AtanDown ^ 2) = (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) := pow_two q11EdgeS005G028082F01AtanDown
  have hBridge8 : (q11EdgeS005G028082F01AtanDown ^ 2) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F01AtanDown ^ 2)) = N3.frac (-9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F01AtanH2 = N3.frac (1217831327210102547283859543875652588531288936481475782313317774496169890213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e778aa087482c2c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F01AtanH3 = N3.frac (143840528159855973224442166555888566915526819120639) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_700b6f60635021a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9168054046617448604449 : Int) * (143840528159855973224442166555888566915526819120639 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1318737736263558623473124827837988587431480810665631132991064599923122911 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH3) = N3.frac (-1318737736263558623473124827837988587431480810665631132991064599923122911) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1318737736263558623473124827837988587431480810665631132991064599923122911 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217831327210102547283859543875652588531288936481475782313317774496169890213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH3)) = N3.frac (1217831327210102547283859543875652588531288936481475782313317774496169890213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217831327210102547283859543875652588531288936481475782313317774496169890213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217831327210102547283859543875652588531288936481475782313317774496169890213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH3)) = q11EdgeS005G028082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F01AtanDown ^ 2) 2 3 q11EdgeS005G028082F01AtanH3 q11EdgeS005G028082F01AtanH2 q11EdgeS005G028082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1bf4437c0ece8584 : q11EdgeS005G028082F01AtanH1 = N3.frac (2455899883061125066362109224525673202020120515214652119462342748146381108726439438241915580018387643) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F01AtanH1_exact : hsum (-q11EdgeS005G028082F01AtanDown ^ 2) 1 5 = q11EdgeS005G028082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G028082F01AtanDown = N3.frac (-95749955857) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95749955857 : Int) * (-95749955857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9168054046617448604449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F01AtanDown ^ 2) = (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) := pow_two q11EdgeS005G028082F01AtanDown
  have hBridge8 : (q11EdgeS005G028082F01AtanDown ^ 2) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F01AtanDown ^ 2)) = N3.frac (-9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F01AtanH1 = N3.frac (2455899883061125066362109224525673202020120515214652119462342748146381108726439438241915580018387643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1bf4437c0ece8584
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F01AtanH2 = N3.frac (1217831327210102547283859543875652588531288936481475782313317774496169890213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e778aa087482c2c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9168054046617448604449 : Int) * (1217831327210102547283859543875652588531288936481475782313317774496169890213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11165143427526078804140846100159490346003208107281829826490308888282674550200397034605630393357637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH2) = N3.frac (-11165143427526078804140846100159490346003208107281829826490308888282674550200397034605630393357637) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11165143427526078804140846100159490346003208107281829826490308888282674550200397034605630393357637 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455899883061125066362109224525673202020120515214652119462342748146381108726439438241915580018387643 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH2)) = N3.frac (2455899883061125066362109224525673202020120515214652119462342748146381108726439438241915580018387643) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455899883061125066362109224525673202020120515214652119462342748146381108726439438241915580018387643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455899883061125066362109224525673202020120515214652119462342748146381108726439438241915580018387643 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH2)) = q11EdgeS005G028082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F01AtanDown ^ 2) 1 4 q11EdgeS005G028082F01AtanH2 q11EdgeS005G028082F01AtanH1 q11EdgeS005G028082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_91edb495ec368b2a : q11EdgeS005G028082F01AtanH0 = N3.frac (8924980004710152396672324223047040487067800744367778615376177381813722778402186241895620550488648384043663113467640608124133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F01AtanH0_exact : hsum (-q11EdgeS005G028082F01AtanDown ^ 2) 0 6 = q11EdgeS005G028082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G028082F01AtanDown = N3.frac (-95749955857) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-95749955857 : Int) * (-95749955857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9168054046617448604449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G028082F01AtanDown ^ 2) = (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) := pow_two q11EdgeS005G028082F01AtanDown
  have hBridge8 : (q11EdgeS005G028082F01AtanDown ^ 2) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G028082F01AtanDown ^ 2)) = N3.frac (-9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G028082F01AtanH0 = N3.frac (8924980004710152396672324223047040487067800744367778615376177381813722778402186241895620550488648384043663113467640608124133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91edb495ec368b2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G028082F01AtanH1 = N3.frac (2455899883061125066362109224525673202020120515214652119462342748146381108726439438241915580018387643) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1bf4437c0ece8584
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9168054046617448604449 : Int) * (2455899883061125066362109224525673202020120515214652119462342748146381108726439438241915580018387643 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-22515822860985866485435707943395657484629827785480856582057288599621231886168497496100598627029201881741377417929456423707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH1) = N3.frac (-22515822860985866485435707943395657484629827785480856582057288599621231886168497496100598627029201881741377417929456423707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-22515822860985866485435707943395657484629827785480856582057288599621231886168497496100598627029201881741377417929456423707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8924980004710152396672324223047040487067800744367778615376177381813722778402186241895620550488648384043663113467640608124133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH1)) = N3.frac (8924980004710152396672324223047040487067800744367778615376177381813722778402186241895620550488648384043663113467640608124133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8924980004710152396672324223047040487067800744367778615376177381813722778402186241895620550488648384043663113467640608124133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8924980004710152396672324223047040487067800744367778615376177381813722778402186241895620550488648384043663113467640608124133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G028082F01AtanDown ^ 2)) * q11EdgeS005G028082F01AtanH1)) = q11EdgeS005G028082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G028082F01AtanDown ^ 2) 0 5 q11EdgeS005G028082F01AtanH1 q11EdgeS005G028082F01AtanH0 q11EdgeS005G028082F01AtanH1_exact hBridge33
theorem q11EdgeS005G028082F01AtanP0_exact : (q11EdgeS005G028082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G028082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G028082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G028082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ad72077e8cdce846 : q11EdgeS005G028082F01AtanP1 = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F01AtanP1_exact : (q11EdgeS005G028082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G028082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G028082F01AtanP1 = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad72077e8cdce846
  have hBridge2 : q11EdgeS005G028082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G028082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G028082F01AtanDown = N3.frac (-95749955857) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95749955857 : Int) * (-95749955857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9168054046617448604449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F01AtanDown ^ 2) = (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) := pow_two q11EdgeS005G028082F01AtanDown
  have hBridge10 : (q11EdgeS005G028082F01AtanDown ^ 2) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9168054046617448604449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9168054046617448604449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F01AtanP0 * (q11EdgeS005G028082F01AtanDown ^ 2)) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9168054046617448604449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9168054046617448604449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F01AtanP0 * (q11EdgeS005G028082F01AtanDown ^ 2)) = q11EdgeS005G028082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F01AtanDown ^ 2) 0 q11EdgeS005G028082F01AtanP0 q11EdgeS005G028082F01AtanP1 q11EdgeS005G028082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d19d0906d57a7f76 : q11EdgeS005G028082F01AtanP2 = N3.frac (84053215001698574468812658880444017662593601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F01AtanP2_exact : (q11EdgeS005G028082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G028082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G028082F01AtanP2 = N3.frac (84053215001698574468812658880444017662593601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d19d0906d57a7f76
  have hBridge2 : q11EdgeS005G028082F01AtanP1 = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad72077e8cdce846
  have hBridge3 : q11EdgeS005G028082F01AtanDown = N3.frac (-95749955857) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95749955857 : Int) * (-95749955857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9168054046617448604449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F01AtanDown ^ 2) = (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) := pow_two q11EdgeS005G028082F01AtanDown
  have hBridge10 : (q11EdgeS005G028082F01AtanDown ^ 2) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9168054046617448604449 : Int) * (9168054046617448604449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (84053215001698574468812658880444017662593601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F01AtanP1 * (q11EdgeS005G028082F01AtanDown ^ 2)) = N3.frac (84053215001698574468812658880444017662593601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84053215001698574468812658880444017662593601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (84053215001698574468812658880444017662593601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F01AtanP1 * (q11EdgeS005G028082F01AtanDown ^ 2)) = q11EdgeS005G028082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F01AtanDown ^ 2) 1 q11EdgeS005G028082F01AtanP1 q11EdgeS005G028082F01AtanP2 q11EdgeS005G028082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2ed7d7329e00f024 : q11EdgeS005G028082F01AtanP3 = N3.frac (770604417927529052833480734035193684107791971944998771887287530849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F01AtanP3_exact : (q11EdgeS005G028082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G028082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G028082F01AtanP3 = N3.frac (770604417927529052833480734035193684107791971944998771887287530849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ed7d7329e00f024
  have hBridge2 : q11EdgeS005G028082F01AtanP2 = N3.frac (84053215001698574468812658880444017662593601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d19d0906d57a7f76
  have hBridge3 : q11EdgeS005G028082F01AtanDown = N3.frac (-95749955857) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95749955857 : Int) * (-95749955857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9168054046617448604449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F01AtanDown ^ 2) = (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) := pow_two q11EdgeS005G028082F01AtanDown
  have hBridge10 : (q11EdgeS005G028082F01AtanDown ^ 2) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84053215001698574468812658880444017662593601 : Int) * (9168054046617448604449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (770604417927529052833480734035193684107791971944998771887287530849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F01AtanP2 * (q11EdgeS005G028082F01AtanDown ^ 2)) = N3.frac (770604417927529052833480734035193684107791971944998771887287530849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (770604417927529052833480734035193684107791971944998771887287530849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (770604417927529052833480734035193684107791971944998771887287530849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F01AtanP2 * (q11EdgeS005G028082F01AtanDown ^ 2)) = q11EdgeS005G028082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F01AtanDown ^ 2) 2 q11EdgeS005G028082F01AtanP2 q11EdgeS005G028082F01AtanP3 q11EdgeS005G028082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_dd01cda0fd0cf1f8 : q11EdgeS005G028082F01AtanP4 = N3.frac (7064942952121766290044127578425342830391246565220439582830522755052348844900714086147201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F01AtanP4_exact : (q11EdgeS005G028082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G028082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G028082F01AtanP4 = N3.frac (7064942952121766290044127578425342830391246565220439582830522755052348844900714086147201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dd01cda0fd0cf1f8
  have hBridge2 : q11EdgeS005G028082F01AtanP3 = N3.frac (770604417927529052833480734035193684107791971944998771887287530849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2ed7d7329e00f024
  have hBridge3 : q11EdgeS005G028082F01AtanDown = N3.frac (-95749955857) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95749955857 : Int) * (-95749955857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9168054046617448604449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F01AtanDown ^ 2) = (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) := pow_two q11EdgeS005G028082F01AtanDown
  have hBridge10 : (q11EdgeS005G028082F01AtanDown ^ 2) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (770604417927529052833480734035193684107791971944998771887287530849 : Int) * (9168054046617448604449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (7064942952121766290044127578425342830391246565220439582830522755052348844900714086147201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F01AtanP3 * (q11EdgeS005G028082F01AtanDown ^ 2)) = N3.frac (7064942952121766290044127578425342830391246565220439582830522755052348844900714086147201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7064942952121766290044127578425342830391246565220439582830522755052348844900714086147201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (7064942952121766290044127578425342830391246565220439582830522755052348844900714086147201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F01AtanP3 * (q11EdgeS005G028082F01AtanDown ^ 2)) = q11EdgeS005G028082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F01AtanDown ^ 2) 3 q11EdgeS005G028082F01AtanP3 q11EdgeS005G028082F01AtanP4 q11EdgeS005G028082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1a95de5b94c78c3a : q11EdgeS005G028082F01AtanP5 = N3.frac (64771778821321382886404856183227325381032001566812316895628751357221779785683629704014501742080391620637497249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F01AtanP5_exact : (q11EdgeS005G028082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G028082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G028082F01AtanP5 = N3.frac (64771778821321382886404856183227325381032001566812316895628751357221779785683629704014501742080391620637497249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a95de5b94c78c3a
  have hBridge2 : q11EdgeS005G028082F01AtanP4 = N3.frac (7064942952121766290044127578425342830391246565220439582830522755052348844900714086147201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dd01cda0fd0cf1f8
  have hBridge3 : q11EdgeS005G028082F01AtanDown = N3.frac (-95749955857) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95749955857 : Int) * (-95749955857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9168054046617448604449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F01AtanDown ^ 2) = (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) := pow_two q11EdgeS005G028082F01AtanDown
  have hBridge10 : (q11EdgeS005G028082F01AtanDown ^ 2) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7064942952121766290044127578425342830391246565220439582830522755052348844900714086147201 : Int) * (9168054046617448604449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (64771778821321382886404856183227325381032001566812316895628751357221779785683629704014501742080391620637497249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F01AtanP4 * (q11EdgeS005G028082F01AtanDown ^ 2)) = N3.frac (64771778821321382886404856183227325381032001566812316895628751357221779785683629704014501742080391620637497249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64771778821321382886404856183227325381032001566812316895628751357221779785683629704014501742080391620637497249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (64771778821321382886404856183227325381032001566812316895628751357221779785683629704014501742080391620637497249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F01AtanP4 * (q11EdgeS005G028082F01AtanDown ^ 2)) = q11EdgeS005G028082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F01AtanDown ^ 2) 4 q11EdgeS005G028082F01AtanP4 q11EdgeS005G028082F01AtanP5 q11EdgeS005G028082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4dee1394fe5de588 : q11EdgeS005G028082F01AtanP6 = N3.frac (593831168929425859878923382114018867742479194317533047780440780095215445997374816790314290609322819888355720897138335558115126660801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F01AtanP6_exact : (q11EdgeS005G028082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G028082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G028082F01AtanP6 = N3.frac (593831168929425859878923382114018867742479194317533047780440780095215445997374816790314290609322819888355720897138335558115126660801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4dee1394fe5de588
  have hBridge2 : q11EdgeS005G028082F01AtanP5 = N3.frac (64771778821321382886404856183227325381032001566812316895628751357221779785683629704014501742080391620637497249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1a95de5b94c78c3a
  have hBridge3 : q11EdgeS005G028082F01AtanDown = N3.frac (-95749955857) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-95749955857 : Int) * (-95749955857 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9168054046617448604449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G028082F01AtanDown ^ 2) = (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanDown) := pow_two q11EdgeS005G028082F01AtanDown
  have hBridge10 : (q11EdgeS005G028082F01AtanDown ^ 2) = N3.frac (9168054046617448604449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64771778821321382886404856183227325381032001566812316895628751357221779785683629704014501742080391620637497249 : Int) * (9168054046617448604449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (593831168929425859878923382114018867742479194317533047780440780095215445997374816790314290609322819888355720897138335558115126660801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G028082F01AtanP5 * (q11EdgeS005G028082F01AtanDown ^ 2)) = N3.frac (593831168929425859878923382114018867742479194317533047780440780095215445997374816790314290609322819888355720897138335558115126660801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (593831168929425859878923382114018867742479194317533047780440780095215445997374816790314290609322819888355720897138335558115126660801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (593831168929425859878923382114018867742479194317533047780440780095215445997374816790314290609322819888355720897138335558115126660801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G028082F01AtanP5 * (q11EdgeS005G028082F01AtanDown ^ 2)) = q11EdgeS005G028082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G028082F01AtanDown ^ 2) 5 q11EdgeS005G028082F01AtanP5 q11EdgeS005G028082F01AtanP6 q11EdgeS005G028082F01AtanP5_exact hBridge19
def q11EdgeS005G028082F01AtanSeries : QI := ⟨((-13430396663788879522574471472325391697660335626730374064176600579523934925923476322383168897796435646330337989160720529927094312561040190834596131816969545859033 : Rat) / (45045 * 2 ^ 520)), ((-13430396663647866324119581884837107545458571880509932912836846416161541017652853164112179263720220754451488570737441904158657145384808264770649834084581232984103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G028082F01AtanShifted : QI := ⟨((5555655992084017749466846726083869721266945900729561171625563701839821951326765680742708657035856759930574938289407484073888856968817169230049106423717396540109001245149913463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1111131198419493163209132856736941787299719510173831084843829648248935755323369149513915267143718604647110085160209916232786829837777917368216840665448586634247056187601657781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G028082F01AtanPositive : QI := ⟨((3521143397272606222785460868836137904086167052612554226733726817085587675513571181007805922396258865650225280039360702649259013254168501713203913730274402194449927758827544651 : Rat) / (859165191650390625 * 2 ^ 520)), ((17605716986376479180579846841747869590929858978149164988168017945314800129579073401703842464093554874218460338362855786715771203834177897876359761215452251368419510249627819657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G028082F01AtanValue : QI := ⟨((1312831895873 : Rat) / 1099511627776), ((1312831895875 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3cc52aa5d1c8f792 : q11EdgeS005G028082F01AtanSeries.lo = N3.frac (-13430396663788879522574471472325391697660335626730374064176600579523934925923476322383168897796435646330337989160720529927094312561040190834596131816969545859033) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae7b1bd2cae1a372 : q11EdgeS005G028082F01AtanSeries.hi = N3.frac (-13430396663647866324119581884837107545458571880509932912836846416161541017652853164112179263720220754451488570737441904158657145384808264770649834084581232984103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F01AtanSeries_exact : atser q11EdgeS005G028082F01AtanRatio = q11EdgeS005G028082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G028082F01AtanRatio q11EdgeS005G028082F01AtanDown q11EdgeS005G028082F01AtanUp q11EdgeS005G028082F01AtanH0 q11EdgeS005G028082F01AtanP6 q11EdgeS005G028082F01AtanSeries
    q11EdgeS005G028082F01AtanDown_exact q11EdgeS005G028082F01AtanUp_exact q11EdgeS005G028082F01AtanH0_exact q11EdgeS005G028082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F01AtanDown = N3.frac (-95749955857) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G028082F01AtanUp = N3.frac (-5984372241) (68719476736) := by simp only [q11EdgeS005G028082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G028082F01AtanH0 = N3.frac (8924980004710152396672324223047040487067800744367778615376177381813722778402186241895620550488648384043663113467640608124133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91edb495ec368b2a
  have hBridge7 : q11EdgeS005G028082F01AtanP6 = N3.frac (593831168929425859878923382114018867742479194317533047780440780095215445997374816790314290609322819888355720897138335558115126660801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4dee1394fe5de588
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-95749955857 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G028082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-95749955857 : Int) * (8924980004710152396672324223047040487067800744367778615376177381813722778402186241895620550488648384043663113467640608124133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-854566441475604744061117798050345948671233700639286543795417565758065790628844725653798391710910122551775126275105770425826370326396981 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanH0) = N3.frac (-854566441475604744061117798050345948671233700639286543795417565758065790628844725653798391710910122551775126275105770425826370326396981) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G028082F01AtanDown) = N3.frac (95749955857) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-95749955857) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (95749955857 : Int) * (593831168929425859878923382114018867742479194317533047780440780095215445997374816790314290609322819888355720897138335558115126660801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (56859308211503236031761181202102449927207504099644714566115876522119523211153206045556055750998929636972821944214408067311976835895659562261457 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G028082F01AtanDown) * q11EdgeS005G028082F01AtanP6) = N3.frac (56859308211503236031761181202102449927207504099644714566115876522119523211153206045556055750998929636972821944214408067311976835895659562261457) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (56859308211503236031761181202102449927207504099644714566115876522119523211153206045556055750998929636972821944214408067311976835895659562261457 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (56859308211503236031761181202102449927207504099644714566115876522119523211153206045556055750998929636972821944214408067311976835895659562261457 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G028082F01AtanDown) * q11EdgeS005G028082F01AtanP6) / (13 : Rat)) = N3.frac (56859308211503236031761181202102449927207504099644714566115876522119523211153206045556055750998929636972821944214408067311976835895659562261457) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-854566441475604744061117798050345948671233700639286543795417565758065790628844725653798391710910122551775126275105770425826370326396981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (56859308211503236031761181202102449927207504099644714566115876522119523211153206045556055750998929636972821944214408067311976835895659562261457 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13430396663788879522574471472325391697660335626730374064176600579523934925923476322383168897796435646330337989160720529927094312561040190834596131816969545859033 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanH0) - (((-q11EdgeS005G028082F01AtanDown) * q11EdgeS005G028082F01AtanP6) / (13 : Rat))) = N3.frac (-13430396663788879522574471472325391697660335626730374064176600579523934925923476322383168897796435646330337989160720529927094312561040190834596131816969545859033) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-854566441475604744061117798050345948671233700639286543795417565758065790628844725653798391710910122551775126275105770425826370326396981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (56859308211503236031761181202102449927207504099644714566115876522119523211153206045556055750998929636972821944214408067311976835895659562261457 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13430396663788485487568565754899691592674605056752378516173190041651991742899178034087315606078539942863983566578336308271020906713133718835123374896203073962023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanH0) + (((-q11EdgeS005G028082F01AtanDown) * q11EdgeS005G028082F01AtanP6) / (13 : Rat))) = N3.frac (-13430396663788485487568565754899691592674605056752378516173190041651991742899178034087315606078539942863983566578336308271020906713133718835123374896203073962023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-5984372241 : Int) * 1099511627776 - (-95749955857 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G028082F01AtanUp - q11EdgeS005G028082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-13430396663788485487568565754899691592674605056752378516173190041651991742899178034087315606078539942863983566578336308271020906713133718835123374896203073962023 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13430396663647866324119581884837107545458571880509932912836846416161541017652853164112179263720220754451488570737441904158657145384808264770649834084581232984103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanH0) + (((-q11EdgeS005G028082F01AtanDown) * q11EdgeS005G028082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G028082F01AtanUp - q11EdgeS005G028082F01AtanDown)) = N3.frac (-13430396663647866324119581884837107545458571880509932912836846416161541017652853164112179263720220754451488570737441904158657145384808264770649834084581232984103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G028082F01AtanSeries.lo = N3.frac (-13430396663788879522574471472325391697660335626730374064176600579523934925923476322383168897796435646330337989160720529927094312561040190834596131816969545859033) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cc52aa5d1c8f792
  have hBridge53 : q11EdgeS005G028082F01AtanSeries.hi = N3.frac (-13430396663647866324119581884837107545458571880509932912836846416161541017652853164112179263720220754451488570737441904158657145384808264770649834084581232984103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae7b1bd2cae1a372
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-13430396663788879522574471472325391697660335626730374064176600579523934925923476322383168897796435646330337989160720529927094312561040190834596131816969545859033 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13430396663788879522574471472325391697660335626730374064176600579523934925923476322383168897796435646330337989160720529927094312561040190834596131816969545859033 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanH0) - (((-q11EdgeS005G028082F01AtanDown) * q11EdgeS005G028082F01AtanP6) / (13 : Rat))) = q11EdgeS005G028082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-13430396663647866324119581884837107545458571880509932912836846416161541017652853164112179263720220754451488570737441904158657145384808264770649834084581232984103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13430396663647866324119581884837107545458571880509932912836846416161541017652853164112179263720220754451488570737441904158657145384808264770649834084581232984103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G028082F01AtanDown * q11EdgeS005G028082F01AtanH0) + (((-q11EdgeS005G028082F01AtanDown) * q11EdgeS005G028082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G028082F01AtanUp - q11EdgeS005G028082F01AtanDown)) = q11EdgeS005G028082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a0ba72eb9c997bc6 : q11EdgeS005G028082F01AtanShifted.lo = N3.frac (5555655992084017749466846726083869721266945900729561171625563701839821951326765680742708657035856759930574938289407484073888856968817169230049106423717396540109001245149913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51ab2fe6dfa85de7 : q11EdgeS005G028082F01AtanShifted.hi = N3.frac (1111131198419493163209132856736941787299719510173831084843829648248935755323369149513915267143718604647110085160209916232786829837777917368216840665448586634247056187601657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F01AtanShifted_exact : atanS q11EdgeS005G028082F01AtanReduced = q11EdgeS005G028082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G028082F01AtanReduced q11EdgeS005G028082F01AtanRatio q11EdgeS005G028082F01AtanIndex q11EdgeS005G028082F01AtanSeries q11EdgeS005G028082F01AtanShifted
    q11EdgeS005G028082F01AtanIndex_exact q11EdgeS005G028082F01AtanRatio_exact q11EdgeS005G028082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G028082F01AtanSeries.lo = N3.frac (-13430396663788879522574471472325391697660335626730374064176600579523934925923476322383168897796435646330337989160720529927094312561040190834596131816969545859033) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cc52aa5d1c8f792
  have hBridge9 : q11EdgeS005G028082F01AtanSeries.hi = N3.frac (-13430396663647866324119581884837107545458571880509932912836846416161541017652853164112179263720220754451488570737441904158657145384808264770649834084581232984103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae7b1bd2cae1a372
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13430396663788879522574471472325391697660335626730374064176600579523934925923476322383168897796435646330337989160720529927094312561040190834596131816969545859033 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5555655992084017749466846726083869721266945900729561171625563701839821951326765680742708657035856759930574938289407484073888856968817169230049106423717396540109001245149913463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G028082F01AtanSeries.lo) = N3.frac (5555655992084017749466846726083869721266945900729561171625563701839821951326765680742708657035856759930574938289407484073888856968817169230049106423717396540109001245149913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13430396663647866324119581884837107545458571880509932912836846416161541017652853164112179263720220754451488570737441904158657145384808264770649834084581232984103 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1111131198419493163209132856736941787299719510173831084843829648248935755323369149513915267143718604647110085160209916232786829837777917368216840665448586634247056187601657781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G028082F01AtanSeries.hi) = N3.frac (1111131198419493163209132856736941787299719510173831084843829648248935755323369149513915267143718604647110085160209916232786829837777917368216840665448586634247056187601657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G028082F01AtanShifted.lo = N3.frac (5555655992084017749466846726083869721266945900729561171625563701839821951326765680742708657035856759930574938289407484073888856968817169230049106423717396540109001245149913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0ba72eb9c997bc6
  have hBridge21 : q11EdgeS005G028082F01AtanShifted.hi = N3.frac (1111131198419493163209132856736941787299719510173831084843829648248935755323369149513915267143718604647110085160209916232786829837777917368216840665448586634247056187601657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51ab2fe6dfa85de7
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5555655992084017749466846726083869721266945900729561171625563701839821951326765680742708657035856759930574938289407484073888856968817169230049106423717396540109001245149913463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5555655992084017749466846726083869721266945900729561171625563701839821951326765680742708657035856759930574938289407484073888856968817169230049106423717396540109001245149913463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G028082F01AtanSeries.lo) = q11EdgeS005G028082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1111131198419493163209132856736941787299719510173831084843829648248935755323369149513915267143718604647110085160209916232786829837777917368216840665448586634247056187601657781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1111131198419493163209132856736941787299719510173831084843829648248935755323369149513915267143718604647110085160209916232786829837777917368216840665448586634247056187601657781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G028082F01AtanSeries.hi) = q11EdgeS005G028082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G028082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6388abd8737eefaa : q11EdgeS005G028082F01AtanPositive.lo = N3.frac (3521143397272606222785460868836137904086167052612554226733726817085587675513571181007805922396258865650225280039360702649259013254168501713203913730274402194449927758827544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_764ddfbf75f87d8a : q11EdgeS005G028082F01AtanPositive.hi = N3.frac (17605716986376479180579846841747869590929858978149164988168017945314800129579073401703842464093554874218460338362855786715771203834177897876359761215452251368419510249627819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G028082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G028082F01AtanPositive_exact : atanP q11EdgeS005G028082F01AtanMagnitude = q11EdgeS005G028082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G028082F01AtanMagnitude q11EdgeS005G028082F01AtanReduced q11EdgeS005G028082F01AtanShifted q11EdgeS005G028082F01AtanPositive
    q11EdgeS005G028082F01AtanReduced_exact q11EdgeS005G028082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F01AtanMagnitude = N3.frac (24946169243417443032589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9870872568725000000000 < (24946169243417443032589 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G028082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G028082F01AtanShifted.lo = N3.frac (5555655992084017749466846726083869721266945900729561171625563701839821951326765680742708657035856759930574938289407484073888856968817169230049106423717396540109001245149913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0ba72eb9c997bc6
  have hBridge24 : q11EdgeS005G028082F01AtanShifted.hi = N3.frac (1111131198419493163209132856736941787299719510173831084843829648248935755323369149513915267143718604647110085160209916232786829837777917368216840665448586634247056187601657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51ab2fe6dfa85de7
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1111131198419493163209132856736941787299719510173831084843829648248935755323369149513915267143718604647110085160209916232786829837777917368216840665448586634247056187601657781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3521143397272606222785460868836137904086167052612554226733726817085587675513571181007805922396258865650225280039360702649259013254168501713203913730274402194449927758827544651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082F01AtanShifted.hi) = N3.frac (3521143397272606222785460868836137904086167052612554226733726817085587675513571181007805922396258865650225280039360702649259013254168501713203913730274402194449927758827544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5555655992084017749466846726083869721266945900729561171625563701839821951326765680742708657035856759930574938289407484073888856968817169230049106423717396540109001245149913463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17605716986376479180579846841747869590929858978149164988168017945314800129579073401703842464093554874218460338362855786715771203834177897876359761215452251368419510249627819657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082F01AtanShifted.lo) = N3.frac (17605716986376479180579846841747869590929858978149164988168017945314800129579073401703842464093554874218460338362855786715771203834177897876359761215452251368419510249627819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G028082F01AtanPositive.lo = N3.frac (3521143397272606222785460868836137904086167052612554226733726817085587675513571181007805922396258865650225280039360702649259013254168501713203913730274402194449927758827544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6388abd8737eefaa
  have hBridge46 : q11EdgeS005G028082F01AtanPositive.hi = N3.frac (17605716986376479180579846841747869590929858978149164988168017945314800129579073401703842464093554874218460338362855786715771203834177897876359761215452251368419510249627819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_764ddfbf75f87d8a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3521143397272606222785460868836137904086167052612554226733726817085587675513571181007805922396258865650225280039360702649259013254168501713203913730274402194449927758827544651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3521143397272606222785460868836137904086167052612554226733726817085587675513571181007805922396258865650225280039360702649259013254168501713203913730274402194449927758827544651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G028082F01AtanShifted.hi) = q11EdgeS005G028082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17605716986376479180579846841747869590929858978149164988168017945314800129579073401703842464093554874218460338362855786715771203834177897876359761215452251368419510249627819657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17605716986376479180579846841747869590929858978149164988168017945314800129579073401703842464093554874218460338362855786715771203834177897876359761215452251368419510249627819657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G028082F01AtanShifted.lo) = q11EdgeS005G028082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G028082F01AtanValue_exact : atanI q11EdgeS005G028082F01AtanArgument = q11EdgeS005G028082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G028082F01AtanArgument q11EdgeS005G028082F01AtanMagnitude q11EdgeS005G028082F01AtanPositive q11EdgeS005G028082F01AtanValue
    q11EdgeS005G028082F01AtanMagnitude_exact q11EdgeS005G028082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F01AtanArgument = N3.frac (24946169243417443032589) (9870872568725000000000) := by simp only [q11EdgeS005G028082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9870872568725000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9870872568725000000000 ≤ (24946169243417443032589 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G028082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G028082F01AtanPositive.lo = N3.frac (3521143397272606222785460868836137904086167052612554226733726817085587675513571181007805922396258865650225280039360702649259013254168501713203913730274402194449927758827544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6388abd8737eefaa
  have hBridge10 : q11EdgeS005G028082F01AtanPositive.hi = N3.frac (17605716986376479180579846841747869590929858978149164988168017945314800129579073401703842464093554874218460338362855786715771203834177897876359761215452251368419510249627819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_764ddfbf75f87d8a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1312831895873 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3521143397272606222785460868836137904086167052612554226733726817085587675513571181007805922396258865650225280039360702649259013254168501713203913730274402194449927758827544651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2542953740694327016940887383307063308063806191577364487394665889004771604159877650914544472049702609543703360347764755504087868469091168777963215744482619834081172486331826176 rfl
  have hInt13 : (3521143397272606222785460868836137904086167052612554226733726817085587675513571181007805922396258865650225280039360702649259013254168501713203913730274402194449927758827544651 : Int) * 1099511627776 < ((1312831895873 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 406043857959307193753995214564920768168166627702832581450831304513035333021093655579793554126704445633530453382754112468115957953096981823780454760786218565918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS005G028082F01AtanPositive.lo) = N3.frac (1312831895873) 1099511627776 := root129_rdn_cert (1312831895873 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1312831895875 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17605716986376479180579846841747869590929858978149164988168017945314800129579073401703842464093554874218460338362855786715771203834177897876359761215452251368419510249627819657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12756086365780608940336703155663397752626922291946286466011119627563814904394761810457785012932288647757015119415436499911612406673330245330254032466195387005000089241839992831 rfl
  have hInt17 : (17605716986376479180579846841747869590929858978149164988168017945314800129579073401703842464093554874218460338362855786715771203834177897876359761215452251368419510249627819657 : Int) * 1099511627776 ≤ (1312831895875 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1988901627487562113137709833696522628532941804454698878216366340025219781510094722013905117949746628129153949237157839949406725437610507678464320060148804994999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS005G028082F01AtanPositive.hi) = N3.frac (1312831895875) 1099511627776 := root129_rup_cert (1312831895875 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G028082F01AtanValue.lo = N3.frac (1312831895873) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G028082F01AtanValue.hi = N3.frac (1312831895875) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1312831895873 : Int) * 1099511627776 = (1312831895873 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G028082F01AtanPositive.lo) = q11EdgeS005G028082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1312831895875 : Int) * 1099511627776 = (1312831895875 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G028082F01AtanPositive.hi) = q11EdgeS005G028082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G028082F01 : EV := ⟨⟨((-30251485023 : Rat) / 1099511627776), ((-30251484211 : Rat) / 1099511627776)⟩, ⟨((140125123205 : Rat) / 274877906944), ((560500493343 : Rat) / 1099511627776)⟩, ⟨((1312831895873 : Rat) / 1099511627776), ((1312831895875 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G028082F01AtU_exact : edge q11EdgeS005G028082F01U q11EdgeS005G028082Y = q11EdgeS005G028082F01 := by
  refine q11Edge082_exact q11EdgeS005G028082F01U q11EdgeS005G028082Y q11EdgeS005G028082F01LogArgument q11EdgeS005G028082F01AtanArgument q11EdgeS005G028082F01LogValue q11EdgeS005G028082F01AtanValue q11EdgeS005G028082F01
    q11EdgeS005G028082F01LogArgument_exact q11EdgeS005G028082F01AtanArgument_exact q11EdgeS005G028082F01LogValue_exact q11EdgeS005G028082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G028082F01U = N3.frac (24946169243417443032589) (16113808892737770805000) := by simp only [q11EdgeS005G028082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (16113808892737770805000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 16113808892737770805000 ≤ (24946169243417443032589 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G028082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (3222761778547554161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 3222761778547554161 ≤ (1974174513745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G028082F01LogValue.lo = N3.frac (140125123205) (137438953472) := by simp only [q11EdgeS005G028082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G028082F01LogValue.hi = N3.frac (560500493343) (549755813888) := by simp only [q11EdgeS005G028082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (140125123205 : Int) * (274877906944 : Int) = (140125123205 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F01LogValue.lo) = N3.frac (140125123205) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (560500493343 : Int) * (1099511627776 : Int) = (560500493343 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F01LogValue.hi) = N3.frac (560500493343) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G028082F01AtanValue.lo = N3.frac (1312831895873) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G028082F01AtanValue.hi = N3.frac (1312831895875) (1099511627776) := by simp only [q11EdgeS005G028082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((140125123205 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-134752783739 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F01LogValue.lo) - (1 : Rat)) = N3.frac (-134752783739) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4429330061331372640730789969920000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (24946169243417443032589 : Int) * (-134752783739 : Int) * (4429330061331372640730789969920000 : Int) = (-3361565749174723950270817846270271 : Int) * 16113808892737770805000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F01LogValue.lo) - (1 : Rat))) = N3.frac (-3361565749174723950270817846270271) (4429330061331372640730789969920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1974174513745000000 : Int) * (1312831895873 : Int) * (55366625766642158009134874624 : Int) = (40496238588500097613662265625 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G028082Y * q11EdgeS005G028082F01AtanValue.lo) = N3.frac (40496238588500097613662265625) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4429330061331372640730789969920000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4429330061331372640730789969920000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-3361565749174723950270817846270271 : Int) * 55366625766642158009134874624 + (40496238588500097613662265625 : Int) * 4429330061331372640730789969920000) * (4429330061331372640730789969920000 : Int) = (-121866662094716141177836596270271 : Int) * 4429330061331372640730789969920000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F01AtanValue.lo)) = N3.frac (-121866662094716141177836596270271) (4429330061331372640730789969920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((560500493343 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-539011134433 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F01LogValue.hi) - (1 : Rat)) = N3.frac (-539011134433) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (24946169243417443032589 : Int) * (-539011134433 : Int) * (17717320245325490562923159879680000 : Int) = (-13446262983652049286775948679037037 : Int) * 16113808892737770805000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F01LogValue.hi) - (1 : Rat))) = N3.frac (-13446262983652049286775948679037037) (17717320245325490562923159879680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1974174513745000000 : Int) * (1312831895875 : Int) * (55366625766642158009134874624 : Int) = (40496238588561790567216796875 : Int) * 3222761778547554161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G028082Y * q11EdgeS005G028082F01AtanValue.hi) = N3.frac (40496238588561790567216796875) (55366625766642158009134874624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (55366625766642158009134874624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (17717320245325490562923159879680000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-13446262983652049286775948679037037 : Int) * 55366625766642158009134874624 + (40496238588561790567216796875 : Int) * 17717320245325490562923159879680000) * (17717320245325490562923159879680000 : Int) = (-487466635312276305266573679037037 : Int) * 17717320245325490562923159879680000 * 55366625766642158009134874624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F01AtanValue.hi)) = N3.frac (-487466635312276305266573679037037) (17717320245325490562923159879680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4429330061331372640730789969920000 : Nat) := by decide +kernel
  have hInt79 : (-30251485023 : Int) * 4429330061331372640730789969920000 ≤ (-121866662094716141177836596270271 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-121866662094716141177836596270271 : Int) * 1099511627776 < ((-30251485023 : Int)+1) * 4429330061331372640730789969920000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F01AtanValue.lo))) = N3.frac (-30251485023) 1099511627776 := root129_rdn_cert (-30251485023 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17717320245325490562923159879680000 : Nat) := by decide +kernel
  have hInt83 : ((-30251484211 : Int)-1) * 17717320245325490562923159879680000 < (-487466635312276305266573679037037 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-487466635312276305266573679037037 : Int) * 1099511627776 ≤ (-30251484211 : Int) * 17717320245325490562923159879680000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F01AtanValue.hi))) = N3.frac (-30251484211) 1099511627776 := root129_rup_cert (-30251484211 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G028082F01.g.lo = N3.frac (-30251485023) (1099511627776) := by simp only [q11EdgeS005G028082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-30251485023 : Int) * 1099511627776 = (-30251485023 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F01AtanValue.lo))) = q11EdgeS005G028082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G028082F01.g.hi = N3.frac (-30251484211) (1099511627776) := by simp only [q11EdgeS005G028082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-30251484211 : Int) * 1099511627776 = (-30251484211 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G028082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G028082Y * q11EdgeS005G028082F01AtanValue.hi))) = q11EdgeS005G028082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G028082F01.l.lo = N3.frac (140125123205) (274877906944) := by simp only [q11EdgeS005G028082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (140125123205 : Int) * 274877906944 = (140125123205 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F01LogValue.lo) = q11EdgeS005G028082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G028082F01.l.hi = N3.frac (560500493343) (1099511627776) := by simp only [q11EdgeS005G028082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (560500493343 : Int) * 1099511627776 = (560500493343 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G028082F01LogValue.hi) = q11EdgeS005G028082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G028082F01.a.lo = N3.frac (1312831895873) (1099511627776) := by simp only [q11EdgeS005G028082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1312831895873 : Int) * 1099511627776 = (1312831895873 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G028082F01AtanValue.lo = q11EdgeS005G028082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G028082F01.a.hi = N3.frac (1312831895875) (1099511627776) := by simp only [q11EdgeS005G028082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1312831895875 : Int) * 1099511627776 = (1312831895875 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G028082F01AtanValue.hi = q11EdgeS005G028082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G028082F01_exact : edge (q11EdgeS005G028082X + frequencyEdge 1) q11EdgeS005G028082Y = q11EdgeS005G028082F01 := by
  rw [q11EdgeS005G028082F01U_exact]
  exact q11EdgeS005G028082F01AtU_exact

end Li2Lean.P0.Q11Data
end
