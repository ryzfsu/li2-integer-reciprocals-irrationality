/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G026.Coordinates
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

def q11EdgeS005G026082F02U : Rat := ((30951010330995850411589 : Rat) / 11811754332707400805000)
def q11EdgeS005G026082F02LogArgument : Rat := ((1027198660379600462355319124471001980705504921 : Rat) / 139517540416232055270338490418914648025000000)
def q11EdgeS005G026082F02AtanArgument : Rat := ((30951010330995850411589 : Rat) / 8320674243725000000000)
theorem q11EdgeS005G026082F02U_exact : q11EdgeS005G026082X + frequencyEdge 2 = q11EdgeS005G026082F02U := by
  have hBridge1 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1421624499227348399089 : Int) * 2 + (5 : Int) * 11811754332707400805000) * (11811754332707400805000 : Int) = (30951010330995850411589 : Int) * 11811754332707400805000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082X + frequencyEdge 2) = N3.frac (30951010330995850411589) (11811754332707400805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G026082F02U = N3.frac (30951010330995850411589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30951010330995850411589 : Int) * 11811754332707400805000 = (30951010330995850411589 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G026082X + frequencyEdge 2) = q11EdgeS005G026082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G026082F02LogArgument_exact : q11EdgeS005G026082F02U ^ 2 + q11EdgeS005G026082Y ^ 2 = q11EdgeS005G026082F02LogArgument := by
  have hBridge1 : q11EdgeS005G026082F02U = N3.frac (30951010330995850411589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (30951010330995850411589 : Int) * (30951010330995850411589 : Int) * (139517540416232055270338490418914648025000000 : Int) = (957965040509411861653443499471001980705504921 : Int) * 11811754332707400805000 * 11811754332707400805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F02U * q11EdgeS005G026082F02U) = N3.frac (957965040509411861653443499471001980705504921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F02U ^ 2) = (q11EdgeS005G026082F02U * q11EdgeS005G026082F02U) := pow_two q11EdgeS005G026082F02U
  have hBridge8 : (q11EdgeS005G026082F02U ^ 2) = N3.frac (957965040509411861653443499471001980705504921) (139517540416232055270338490418914648025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1664134848745000000 : Int) * (1664134848745000000 : Int) * (5580701616649282210813539616756585921 : Int) = (2769344794807544028075025000000000000 : Int) * 2362350866541480161 * 2362350866541480161 := by decide +kernel
  have hBridge14 : (q11EdgeS005G026082Y * q11EdgeS005G026082Y) = N3.frac (2769344794807544028075025000000000000) (5580701616649282210813539616756585921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G026082Y ^ 2) = (q11EdgeS005G026082Y * q11EdgeS005G026082Y) := pow_two q11EdgeS005G026082Y
  have hBridge16 : (q11EdgeS005G026082Y ^ 2) = N3.frac (2769344794807544028075025000000000000) (5580701616649282210813539616756585921) := hBridge15.trans hBridge14
  have hInt17 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((957965040509411861653443499471001980705504921 : Int) * 5580701616649282210813539616756585921 + (2769344794807544028075025000000000000 : Int) * 139517540416232055270338490418914648025000000) * (139517540416232055270338490418914648025000000 : Int) = (1027198660379600462355319124471001980705504921 : Int) * 139517540416232055270338490418914648025000000 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G026082F02U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = N3.frac (1027198660379600462355319124471001980705504921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082F02LogArgument = N3.frac (1027198660379600462355319124471001980705504921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1027198660379600462355319124471001980705504921 : Int) * 139517540416232055270338490418914648025000000 = (1027198660379600462355319124471001980705504921 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G026082F02U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = q11EdgeS005G026082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G026082F02AtanArgument_exact : q11EdgeS005G026082F02U / q11EdgeS005G026082Y = q11EdgeS005G026082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G026082F02U = N3.frac (30951010330995850411589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1664134848745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (30951010330995850411589 : Int) * 2362350866541480161 * (8320674243725000000000 : Int) = (30951010330995850411589 : Int) * 11811754332707400805000 * (1664134848745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F02U / q11EdgeS005G026082Y) = N3.frac (30951010330995850411589) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G026082F02AtanArgument = N3.frac (30951010330995850411589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (30951010330995850411589 : Int) * 8320674243725000000000 = (30951010330995850411589 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082F02U / q11EdgeS005G026082Y) = q11EdgeS005G026082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G026082F02LogK : Int := 3
def q11EdgeS005G026082F02LogDown : Rat := ((3952715049 : Rat) / 4294967296)
def q11EdgeS005G026082F02LogUp : Rat := ((1011895052545 : Rat) / 1099511627776)
def q11EdgeS005G026082F02LogY : Rat := ((-342252247 : Rat) / 8247682345)
theorem q11EdgeS005G026082F02LogK_exact : logRed q11EdgeS005G026082F02LogArgument = q11EdgeS005G026082F02LogK := by
  have hBridge1 : q11EdgeS005G026082F02LogArgument = N3.frac (1027198660379600462355319124471001980705504921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139517540416232055270338490418914648025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (37110883820545173693721162759424979659973481 : Int) * 1027198660379600462355319124471001980705504921 + (-273229086695768053460045762294073030421228543 : Int) * 139517540416232055270338490418914648025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G026082F02LogArgument.num = (1027198660379600462355319124471001980705504921 : Int) ∧ q11EdgeS005G026082F02LogArgument.den = (139517540416232055270338490418914648025000000 : Nat) := N3.canonical hInt2 (37110883820545173693721162759424979659973481) (-273229086695768053460045762294073030421228543) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1027198660379600462355319124471001980705504921 := by decide +kernel
  have hInt6 : (1027198660379600462355319124471001980705504921 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1027198660379600462355319124471001980705504921 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 139517540416232055270338490418914648025000000 := by decide +kernel
  have hInt9 : (139517540416232055270338490418914648025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 139517540416232055270338490418914648025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1116140323329856442162707923351317184200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1027198660379600462355319124471001980705504921 : Int) * 1 * (1116140323329856442162707923351317184200000000 : Int) = (1027198660379600462355319124471001980705504921 : Int) * 139517540416232055270338490418914648025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082F02LogArgument / pow2z (3 : Int)) = N3.frac (1027198660379600462355319124471001980705504921) (1116140323329856442162707923351317184200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1116140323329856442162707923351317184200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1027198660379600462355319124471001980705504921 : Int) * 3 ≤ (4 : Int) * 1116140323329856442162707923351317184200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G026082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1116140323329856442162707923351317184200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1116140323329856442162707923351317184200000000 ≤ (1027198660379600462355319124471001980705504921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G026082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 146 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G026082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G026082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1027198660379600462355319124471001980705504921 : Int) - (Nat.log2 139517540416232055270338490418914648025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G026082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G026082F02LogDown_exact : rdn (q11EdgeS005G026082F02LogArgument / pow2z q11EdgeS005G026082F02LogK) = q11EdgeS005G026082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G026082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G026082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F02LogArgument = N3.frac (1027198660379600462355319124471001980705504921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1116140323329856442162707923351317184200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1027198660379600462355319124471001980705504921 : Int) * 1 * (1116140323329856442162707923351317184200000000 : Int) = (1027198660379600462355319124471001980705504921 : Int) * 139517540416232055270338490418914648025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F02LogArgument / pow2z q11EdgeS005G026082F02LogK) = N3.frac (1027198660379600462355319124471001980705504921) (1116140323329856442162707923351317184200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1116140323329856442162707923351317184200000000 : Nat) := by decide +kernel
  have hInt17 : (1011895052544 : Int) * 1116140323329856442162707923351317184200000000 ≤ (1027198660379600462355319124471001980705504921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1027198660379600462355319124471001980705504921 : Int) * 1099511627776 < ((1011895052544 : Int)+1) * 1116140323329856442162707923351317184200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G026082F02LogArgument / pow2z q11EdgeS005G026082F02LogK)) = N3.frac (1011895052544) 1099511627776 := root129_rdn_cert (1011895052544 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082F02LogDown = N3.frac (3952715049) (4294967296) := by simp only [q11EdgeS005G026082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1011895052544 : Int) * 4294967296 = (3952715049 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G026082F02LogArgument / pow2z q11EdgeS005G026082F02LogK)) = q11EdgeS005G026082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082F02LogUp_exact : rup (q11EdgeS005G026082F02LogArgument / pow2z q11EdgeS005G026082F02LogK) = q11EdgeS005G026082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G026082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G026082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F02LogArgument = N3.frac (1027198660379600462355319124471001980705504921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1116140323329856442162707923351317184200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1027198660379600462355319124471001980705504921 : Int) * 1 * (1116140323329856442162707923351317184200000000 : Int) = (1027198660379600462355319124471001980705504921 : Int) * 139517540416232055270338490418914648025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F02LogArgument / pow2z q11EdgeS005G026082F02LogK) = N3.frac (1027198660379600462355319124471001980705504921) (1116140323329856442162707923351317184200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1116140323329856442162707923351317184200000000 : Nat) := by decide +kernel
  have hInt17 : ((1011895052545 : Int)-1) * 1116140323329856442162707923351317184200000000 < (1027198660379600462355319124471001980705504921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1027198660379600462355319124471001980705504921 : Int) * 1099511627776 ≤ (1011895052545 : Int) * 1116140323329856442162707923351317184200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G026082F02LogArgument / pow2z q11EdgeS005G026082F02LogK)) = N3.frac (1011895052545) 1099511627776 := root129_rup_cert (1011895052545 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082F02LogUp = N3.frac (1011895052545) (1099511627776) := by simp only [q11EdgeS005G026082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1011895052545 : Int) * 1099511627776 = (1011895052545 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G026082F02LogArgument / pow2z q11EdgeS005G026082F02LogK)) = q11EdgeS005G026082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082F02LogY_exact : logCoordinate q11EdgeS005G026082F02LogDown = q11EdgeS005G026082F02LogY := by
  have hBridge1 : q11EdgeS005G026082F02LogDown = N3.frac (3952715049) (4294967296) := by simp only [q11EdgeS005G026082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((3952715049 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (-342252247 : Int) * 4294967296 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082F02LogDown - (1 : Rat)) = N3.frac (-342252247) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((3952715049 : Int) * 1 + (1 : Int) * 4294967296) * (4294967296 : Int) = (8247682345 : Int) * 4294967296 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082F02LogDown + (1 : Rat)) = N3.frac (8247682345) (4294967296) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-342252247 : Int) * 4294967296 * (8247682345 : Int) = (-342252247 : Int) * 4294967296 * (8247682345 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G026082F02LogDown - (1 : Rat)) / (q11EdgeS005G026082F02LogDown + (1 : Rat))) = N3.frac (-342252247) (8247682345) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G026082F02LogDown = ((q11EdgeS005G026082F02LogDown - (1 : Rat)) / (q11EdgeS005G026082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G026082F02LogDown = N3.frac (-342252247) (8247682345) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G026082F02LogY = N3.frac (-342252247) (8247682345) := by simp only [q11EdgeS005G026082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-342252247 : Int) * 8247682345 = (-342252247 : Int) * 8247682345 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G026082F02LogDown = q11EdgeS005G026082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G026082F02LogH0 : Rat := ((144279265634647084547349401263871473212831956892700467890218798520309692346208052889778980681017599716 : Rat) / 144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875)
def q11EdgeS005G026082F02LogH1 : Rat := ((707323971413095228239529507633495290054995719805193008575783138397358549031819649 : Rat) / 2119779083143203616937964545408957454655549153211403213427547438093205046351171875)
def q11EdgeS005G026082F02LogH2 : Rat := ((6240096563297048948903301669971483053368731794434028353218336 : Rat) / 31162102410223201961247194923980597364819465771641848178421875)
def q11EdgeS005G026082F02LogH3 : Rat := ((65531022879498895767260364430547946990329 : Rat) / 458102749643764044147251281238941759111875)
def q11EdgeS005G026082F02LogH4 : Rat := ((749321134109460630356 : Rat) / 6734402142338445203475)
def q11EdgeS005G026082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082F02LogP1 : Rat := ((117136600576549009 : Rat) / 68024264064024699025)
def q11EdgeS005G026082F02LogP2 : Rat := ((13720983194629981627667559778882081 : Rat) / 4627300501452162062093447285241835950625)
def q11EdgeS005G026082F02LogP3 : Rat := ((1607229327986913569297013911914937341227322928407729 : Rat) / 314768711214375777386335302262430276412317836077190385640625)
def q11EdgeS005G026082F02LogP4 : Rat := ((188265379827318376287907583141261446938178851317432666877854102890561 : Rat) / 21411909930739430474120853994029873279348981345569729428561085233264697437890625)
def q11EdgeS005G026082F02LogP5 : Rat := ((22052766599224879884335116379666901349098075077342684318828593421304394700736980004049 : Rat) / 1456529415243731822647242771800843252284712638751318783647449845848408081282339649743635896494140625)
def q11EdgeS005G026082F02LogP6 : Rat := ((2583186112741265793550813458775935929165381304027917305630420413574429938219315583997043484387266937441 : Rat) / 99079341559559095280996398143876714026689642171287209591659748185608483390110304051308152665654303010348406191650390625)
theorem q11EdgeS005G026082F02LogH6_exact : hsum (q11EdgeS005G026082F02LogY ^ 2) 6 0 = q11EdgeS005G026082F02LogH6 := by
  have hBridge1 : q11EdgeS005G026082F02LogY = N3.frac (-342252247) (8247682345) := by simp only [q11EdgeS005G026082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-342252247 : Int) * (-342252247 : Int) * (68024264064024699025 : Int) = (117136600576549009 : Int) * 8247682345 * 8247682345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) = N3.frac (117136600576549009) (68024264064024699025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F02LogY ^ 2) = (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) := pow_two q11EdgeS005G026082F02LogY
  have hBridge8 : (q11EdgeS005G026082F02LogY ^ 2) = N3.frac (117136600576549009) (68024264064024699025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G026082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G026082F02LogH5_exact : hsum (q11EdgeS005G026082F02LogY ^ 2) 5 1 = q11EdgeS005G026082F02LogH5 := by
  have hBridge1 : q11EdgeS005G026082F02LogY = N3.frac (-342252247) (8247682345) := by simp only [q11EdgeS005G026082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-342252247 : Int) * (-342252247 : Int) * (68024264064024699025 : Int) = (117136600576549009 : Int) * 8247682345 * 8247682345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) = N3.frac (117136600576549009) (68024264064024699025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F02LogY ^ 2) = (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) := pow_two q11EdgeS005G026082F02LogY
  have hBridge8 : (q11EdgeS005G026082F02LogY ^ 2) = N3.frac (117136600576549009) (68024264064024699025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117136600576549009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 68024264064024699025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH6)) = q11EdgeS005G026082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F02LogY ^ 2) 5 0 q11EdgeS005G026082F02LogH6 q11EdgeS005G026082F02LogH5 q11EdgeS005G026082F02LogH6_exact hBridge32
theorem q11EdgeS005G026082F02LogH4_exact : hsum (q11EdgeS005G026082F02LogY ^ 2) 4 2 = q11EdgeS005G026082F02LogH4 := by
  have hBridge1 : q11EdgeS005G026082F02LogY = N3.frac (-342252247) (8247682345) := by simp only [q11EdgeS005G026082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-342252247 : Int) * (-342252247 : Int) * (68024264064024699025 : Int) = (117136600576549009 : Int) * 8247682345 * 8247682345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) = N3.frac (117136600576549009) (68024264064024699025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F02LogY ^ 2) = (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) := pow_two q11EdgeS005G026082F02LogY
  have hBridge8 : (q11EdgeS005G026082F02LogY ^ 2) = N3.frac (117136600576549009) (68024264064024699025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F02LogH4 = N3.frac (749321134109460630356) (6734402142338445203475) := by simp only [q11EdgeS005G026082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (748266904704271689275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117136600576549009 : Int) * (1 : Int) * (748266904704271689275 : Int) = (117136600576549009 : Int) * 68024264064024699025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH5) = N3.frac (117136600576549009) (748266904704271689275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (748266904704271689275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6734402142338445203475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 748266904704271689275 + (117136600576549009 : Int) * 9) * (6734402142338445203475 : Int) = (749321134109460630356 : Int) * 9 * 748266904704271689275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH5)) = N3.frac (749321134109460630356) (6734402142338445203475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6734402142338445203475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6734402142338445203475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (749321134109460630356 : Int) * 6734402142338445203475 = (749321134109460630356 : Int) * 6734402142338445203475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH5)) = q11EdgeS005G026082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F02LogY ^ 2) 4 1 q11EdgeS005G026082F02LogH5 q11EdgeS005G026082F02LogH4 q11EdgeS005G026082F02LogH5_exact hBridge32
theorem q11EdgeS005G026082F02LogH3_exact : hsum (q11EdgeS005G026082F02LogY ^ 2) 3 3 = q11EdgeS005G026082F02LogH3 := by
  have hBridge1 : q11EdgeS005G026082F02LogY = N3.frac (-342252247) (8247682345) := by simp only [q11EdgeS005G026082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-342252247 : Int) * (-342252247 : Int) * (68024264064024699025 : Int) = (117136600576549009 : Int) * 8247682345 * 8247682345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) = N3.frac (117136600576549009) (68024264064024699025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F02LogY ^ 2) = (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) := pow_two q11EdgeS005G026082F02LogY
  have hBridge8 : (q11EdgeS005G026082F02LogY ^ 2) = N3.frac (117136600576549009) (68024264064024699025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F02LogH3 = N3.frac (65531022879498895767260364430547946990329) (458102749643764044147251281238941759111875) := by simp only [q11EdgeS005G026082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F02LogH4 = N3.frac (749321134109460630356) (6734402142338445203475) := by simp only [q11EdgeS005G026082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6734402142338445203475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (458102749643764044147251281238941759111875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117136600576549009 : Int) * (749321134109460630356 : Int) * (458102749643764044147251281238941759111875 : Int) = (87772930389746603367324253556267117204 : Int) * 68024264064024699025 * 6734402142338445203475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH4) = N3.frac (87772930389746603367324253556267117204) (458102749643764044147251281238941759111875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (458102749643764044147251281238941759111875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (458102749643764044147251281238941759111875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 458102749643764044147251281238941759111875 + (87772930389746603367324253556267117204 : Int) * 7) * (458102749643764044147251281238941759111875 : Int) = (65531022879498895767260364430547946990329 : Int) * 7 * 458102749643764044147251281238941759111875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH4)) = N3.frac (65531022879498895767260364430547946990329) (458102749643764044147251281238941759111875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (458102749643764044147251281238941759111875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (458102749643764044147251281238941759111875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (65531022879498895767260364430547946990329 : Int) * 458102749643764044147251281238941759111875 = (65531022879498895767260364430547946990329 : Int) * 458102749643764044147251281238941759111875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH4)) = q11EdgeS005G026082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F02LogY ^ 2) 3 2 q11EdgeS005G026082F02LogH4 q11EdgeS005G026082F02LogH3 q11EdgeS005G026082F02LogH4_exact hBridge32
theorem q11EdgeS005G026082F02LogH2_exact : hsum (q11EdgeS005G026082F02LogY ^ 2) 2 4 = q11EdgeS005G026082F02LogH2 := by
  have hBridge1 : q11EdgeS005G026082F02LogY = N3.frac (-342252247) (8247682345) := by simp only [q11EdgeS005G026082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-342252247 : Int) * (-342252247 : Int) * (68024264064024699025 : Int) = (117136600576549009 : Int) * 8247682345 * 8247682345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) = N3.frac (117136600576549009) (68024264064024699025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F02LogY ^ 2) = (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) := pow_two q11EdgeS005G026082F02LogY
  have hBridge8 : (q11EdgeS005G026082F02LogY ^ 2) = N3.frac (117136600576549009) (68024264064024699025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F02LogH2 = N3.frac (6240096563297048948903301669971483053368731794434028353218336) (31162102410223201961247194923980597364819465771641848178421875) := by simp only [q11EdgeS005G026082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F02LogH3 = N3.frac (65531022879498895767260364430547946990329) (458102749643764044147251281238941759111875) := by simp only [q11EdgeS005G026082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (458102749643764044147251281238941759111875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (31162102410223201961247194923980597364819465771641848178421875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117136600576549009 : Int) * (65531022879498895767260364430547946990329 : Int) * (31162102410223201961247194923980597364819465771641848178421875 : Int) = (7676081252408556653862685175363580404838640105658717533961 : Int) * 68024264064024699025 * 458102749643764044147251281238941759111875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH3) = N3.frac (7676081252408556653862685175363580404838640105658717533961) (31162102410223201961247194923980597364819465771641848178421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (31162102410223201961247194923980597364819465771641848178421875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (31162102410223201961247194923980597364819465771641848178421875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 31162102410223201961247194923980597364819465771641848178421875 + (7676081252408556653862685175363580404838640105658717533961 : Int) * 5) * (31162102410223201961247194923980597364819465771641848178421875 : Int) = (6240096563297048948903301669971483053368731794434028353218336 : Int) * 5 * 31162102410223201961247194923980597364819465771641848178421875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH3)) = N3.frac (6240096563297048948903301669971483053368731794434028353218336) (31162102410223201961247194923980597364819465771641848178421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31162102410223201961247194923980597364819465771641848178421875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (31162102410223201961247194923980597364819465771641848178421875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6240096563297048948903301669971483053368731794434028353218336 : Int) * 31162102410223201961247194923980597364819465771641848178421875 = (6240096563297048948903301669971483053368731794434028353218336 : Int) * 31162102410223201961247194923980597364819465771641848178421875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH3)) = q11EdgeS005G026082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F02LogY ^ 2) 2 3 q11EdgeS005G026082F02LogH3 q11EdgeS005G026082F02LogH2 q11EdgeS005G026082F02LogH3_exact hBridge32
theorem q11EdgeS005G026082F02LogH1_exact : hsum (q11EdgeS005G026082F02LogY ^ 2) 1 5 = q11EdgeS005G026082F02LogH1 := by
  have hBridge1 : q11EdgeS005G026082F02LogY = N3.frac (-342252247) (8247682345) := by simp only [q11EdgeS005G026082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-342252247 : Int) * (-342252247 : Int) * (68024264064024699025 : Int) = (117136600576549009 : Int) * 8247682345 * 8247682345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) = N3.frac (117136600576549009) (68024264064024699025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F02LogY ^ 2) = (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) := pow_two q11EdgeS005G026082F02LogY
  have hBridge8 : (q11EdgeS005G026082F02LogY ^ 2) = N3.frac (117136600576549009) (68024264064024699025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F02LogH1 = N3.frac (707323971413095228239529507633495290054995719805193008575783138397358549031819649) (2119779083143203616937964545408957454655549153211403213427547438093205046351171875) := by simp only [q11EdgeS005G026082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F02LogH2 = N3.frac (6240096563297048948903301669971483053368731794434028353218336) (31162102410223201961247194923980597364819465771641848178421875) := by simp only [q11EdgeS005G026082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (31162102410223201961247194923980597364819465771641848178421875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2119779083143203616937964545408957454655549153211403213427547438093205046351171875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117136600576549009 : Int) * (6240096563297048948903301669971483053368731794434028353218336 : Int) * (2119779083143203616937964545408957454655549153211403213427547438093205046351171875 : Int) = (730943698694022593541325830509471836479335401391937433267325699623533581429024 : Int) * 68024264064024699025 * 31162102410223201961247194923980597364819465771641848178421875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH2) = N3.frac (730943698694022593541325830509471836479335401391937433267325699623533581429024) (2119779083143203616937964545408957454655549153211403213427547438093205046351171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2119779083143203616937964545408957454655549153211403213427547438093205046351171875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2119779083143203616937964545408957454655549153211403213427547438093205046351171875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2119779083143203616937964545408957454655549153211403213427547438093205046351171875 + (730943698694022593541325830509471836479335401391937433267325699623533581429024 : Int) * 3) * (2119779083143203616937964545408957454655549153211403213427547438093205046351171875 : Int) = (707323971413095228239529507633495290054995719805193008575783138397358549031819649 : Int) * 3 * 2119779083143203616937964545408957454655549153211403213427547438093205046351171875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH2)) = N3.frac (707323971413095228239529507633495290054995719805193008575783138397358549031819649) (2119779083143203616937964545408957454655549153211403213427547438093205046351171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2119779083143203616937964545408957454655549153211403213427547438093205046351171875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2119779083143203616937964545408957454655549153211403213427547438093205046351171875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (707323971413095228239529507633495290054995719805193008575783138397358549031819649 : Int) * 2119779083143203616937964545408957454655549153211403213427547438093205046351171875 = (707323971413095228239529507633495290054995719805193008575783138397358549031819649 : Int) * 2119779083143203616937964545408957454655549153211403213427547438093205046351171875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH2)) = q11EdgeS005G026082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F02LogY ^ 2) 1 4 q11EdgeS005G026082F02LogH2 q11EdgeS005G026082F02LogH1 q11EdgeS005G026082F02LogH2_exact hBridge32
theorem q11EdgeS005G026082F02LogH0_exact : hsum (q11EdgeS005G026082F02LogY ^ 2) 0 6 = q11EdgeS005G026082F02LogH0 := by
  have hBridge1 : q11EdgeS005G026082F02LogY = N3.frac (-342252247) (8247682345) := by simp only [q11EdgeS005G026082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-342252247 : Int) * (-342252247 : Int) * (68024264064024699025 : Int) = (117136600576549009 : Int) * 8247682345 * 8247682345 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) = N3.frac (117136600576549009) (68024264064024699025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F02LogY ^ 2) = (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) := pow_two q11EdgeS005G026082F02LogY
  have hBridge8 : (q11EdgeS005G026082F02LogY ^ 2) = N3.frac (117136600576549009) (68024264064024699025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F02LogH0 = N3.frac (144279265634647084547349401263871473212831956892700467890218798520309692346208052889778980681017599716) (144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875) := by simp only [q11EdgeS005G026082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F02LogH1 = N3.frac (707323971413095228239529507633495290054995719805193008575783138397358549031819649) (2119779083143203616937964545408957454655549153211403213427547438093205046351171875) := by simp only [q11EdgeS005G026082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2119779083143203616937964545408957454655549153211403213427547438093205046351171875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117136600576549009 : Int) * (707323971413095228239529507633495290054995719805193008575783138397358549031819649 : Int) * (144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875 : Int) = (82853525517634105272366855587991236645405656319908309121263781317292299256427565159026928097677841 : Int) * 68024264064024699025 * 2119779083143203616937964545408957454655549153211403213427547438093205046351171875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH1) = N3.frac (82853525517634105272366855587991236645405656319908309121263781317292299256427565159026928097677841) (144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875 + (82853525517634105272366855587991236645405656319908309121263781317292299256427565159026928097677841 : Int) * 1) * (144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875 : Int) = (144279265634647084547349401263871473212831956892700467890218798520309692346208052889778980681017599716 : Int) * 1 * 144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH1)) = N3.frac (144279265634647084547349401263871473212831956892700467890218798520309692346208052889778980681017599716) (144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (144279265634647084547349401263871473212831956892700467890218798520309692346208052889778980681017599716 : Int) * 144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875 = (144279265634647084547349401263871473212831956892700467890218798520309692346208052889778980681017599716 : Int) * 144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082F02LogY ^ 2) * q11EdgeS005G026082F02LogH1)) = q11EdgeS005G026082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F02LogY ^ 2) 0 5 q11EdgeS005G026082F02LogH1 q11EdgeS005G026082F02LogH0 q11EdgeS005G026082F02LogH1_exact hBridge32
theorem q11EdgeS005G026082F02LogP0_exact : (q11EdgeS005G026082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G026082F02LogP0 := by
  have hBridge1 : q11EdgeS005G026082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G026082F02LogP1_exact : (q11EdgeS005G026082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G026082F02LogP1 := by
  have hBridge1 : q11EdgeS005G026082F02LogP1 = N3.frac (117136600576549009) (68024264064024699025) := by simp only [q11EdgeS005G026082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F02LogY = N3.frac (-342252247) (8247682345) := by simp only [q11EdgeS005G026082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-342252247 : Int) * (-342252247 : Int) * (68024264064024699025 : Int) = (117136600576549009 : Int) * 8247682345 * 8247682345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) = N3.frac (117136600576549009) (68024264064024699025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F02LogY ^ 2) = (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) := pow_two q11EdgeS005G026082F02LogY
  have hBridge10 : (q11EdgeS005G026082F02LogY ^ 2) = N3.frac (117136600576549009) (68024264064024699025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (117136600576549009 : Int) * (68024264064024699025 : Int) = (117136600576549009 : Int) * 1 * 68024264064024699025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F02LogP0 * (q11EdgeS005G026082F02LogY ^ 2)) = N3.frac (117136600576549009) (68024264064024699025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (117136600576549009 : Int) * 68024264064024699025 = (117136600576549009 : Int) * 68024264064024699025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F02LogP0 * (q11EdgeS005G026082F02LogY ^ 2)) = q11EdgeS005G026082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F02LogY ^ 2) 0 q11EdgeS005G026082F02LogP0 q11EdgeS005G026082F02LogP1 q11EdgeS005G026082F02LogP0_exact hBridge19
theorem q11EdgeS005G026082F02LogP2_exact : (q11EdgeS005G026082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G026082F02LogP2 := by
  have hBridge1 : q11EdgeS005G026082F02LogP2 = N3.frac (13720983194629981627667559778882081) (4627300501452162062093447285241835950625) := by simp only [q11EdgeS005G026082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F02LogP1 = N3.frac (117136600576549009) (68024264064024699025) := by simp only [q11EdgeS005G026082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F02LogY = N3.frac (-342252247) (8247682345) := by simp only [q11EdgeS005G026082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-342252247 : Int) * (-342252247 : Int) * (68024264064024699025 : Int) = (117136600576549009 : Int) * 8247682345 * 8247682345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) = N3.frac (117136600576549009) (68024264064024699025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F02LogY ^ 2) = (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) := pow_two q11EdgeS005G026082F02LogY
  have hBridge10 : (q11EdgeS005G026082F02LogY ^ 2) = N3.frac (117136600576549009) (68024264064024699025) := hBridge9.trans hBridge8
  have hInt11 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4627300501452162062093447285241835950625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (117136600576549009 : Int) * (117136600576549009 : Int) * (4627300501452162062093447285241835950625 : Int) = (13720983194629981627667559778882081 : Int) * 68024264064024699025 * 68024264064024699025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F02LogP1 * (q11EdgeS005G026082F02LogY ^ 2)) = N3.frac (13720983194629981627667559778882081) (4627300501452162062093447285241835950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4627300501452162062093447285241835950625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4627300501452162062093447285241835950625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13720983194629981627667559778882081 : Int) * 4627300501452162062093447285241835950625 = (13720983194629981627667559778882081 : Int) * 4627300501452162062093447285241835950625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F02LogP1 * (q11EdgeS005G026082F02LogY ^ 2)) = q11EdgeS005G026082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F02LogY ^ 2) 1 q11EdgeS005G026082F02LogP1 q11EdgeS005G026082F02LogP2 q11EdgeS005G026082F02LogP1_exact hBridge19
theorem q11EdgeS005G026082F02LogP3_exact : (q11EdgeS005G026082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G026082F02LogP3 := by
  have hBridge1 : q11EdgeS005G026082F02LogP3 = N3.frac (1607229327986913569297013911914937341227322928407729) (314768711214375777386335302262430276412317836077190385640625) := by simp only [q11EdgeS005G026082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F02LogP2 = N3.frac (13720983194629981627667559778882081) (4627300501452162062093447285241835950625) := by simp only [q11EdgeS005G026082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F02LogY = N3.frac (-342252247) (8247682345) := by simp only [q11EdgeS005G026082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-342252247 : Int) * (-342252247 : Int) * (68024264064024699025 : Int) = (117136600576549009 : Int) * 8247682345 * 8247682345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) = N3.frac (117136600576549009) (68024264064024699025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F02LogY ^ 2) = (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) := pow_two q11EdgeS005G026082F02LogY
  have hBridge10 : (q11EdgeS005G026082F02LogY ^ 2) = N3.frac (117136600576549009) (68024264064024699025) := hBridge9.trans hBridge8
  have hInt11 : (4627300501452162062093447285241835950625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (314768711214375777386335302262430276412317836077190385640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13720983194629981627667559778882081 : Int) * (117136600576549009 : Int) * (314768711214375777386335302262430276412317836077190385640625 : Int) = (1607229327986913569297013911914937341227322928407729 : Int) * 4627300501452162062093447285241835950625 * 68024264064024699025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F02LogP2 * (q11EdgeS005G026082F02LogY ^ 2)) = N3.frac (1607229327986913569297013911914937341227322928407729) (314768711214375777386335302262430276412317836077190385640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (314768711214375777386335302262430276412317836077190385640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (314768711214375777386335302262430276412317836077190385640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1607229327986913569297013911914937341227322928407729 : Int) * 314768711214375777386335302262430276412317836077190385640625 = (1607229327986913569297013911914937341227322928407729 : Int) * 314768711214375777386335302262430276412317836077190385640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F02LogP2 * (q11EdgeS005G026082F02LogY ^ 2)) = q11EdgeS005G026082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F02LogY ^ 2) 2 q11EdgeS005G026082F02LogP2 q11EdgeS005G026082F02LogP3 q11EdgeS005G026082F02LogP2_exact hBridge19
theorem q11EdgeS005G026082F02LogP4_exact : (q11EdgeS005G026082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G026082F02LogP4 := by
  have hBridge1 : q11EdgeS005G026082F02LogP4 = N3.frac (188265379827318376287907583141261446938178851317432666877854102890561) (21411909930739430474120853994029873279348981345569729428561085233264697437890625) := by simp only [q11EdgeS005G026082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F02LogP3 = N3.frac (1607229327986913569297013911914937341227322928407729) (314768711214375777386335302262430276412317836077190385640625) := by simp only [q11EdgeS005G026082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F02LogY = N3.frac (-342252247) (8247682345) := by simp only [q11EdgeS005G026082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-342252247 : Int) * (-342252247 : Int) * (68024264064024699025 : Int) = (117136600576549009 : Int) * 8247682345 * 8247682345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) = N3.frac (117136600576549009) (68024264064024699025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F02LogY ^ 2) = (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) := pow_two q11EdgeS005G026082F02LogY
  have hBridge10 : (q11EdgeS005G026082F02LogY ^ 2) = N3.frac (117136600576549009) (68024264064024699025) := hBridge9.trans hBridge8
  have hInt11 : (314768711214375777386335302262430276412317836077190385640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21411909930739430474120853994029873279348981345569729428561085233264697437890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1607229327986913569297013911914937341227322928407729 : Int) * (117136600576549009 : Int) * (21411909930739430474120853994029873279348981345569729428561085233264697437890625 : Int) = (188265379827318376287907583141261446938178851317432666877854102890561 : Int) * 314768711214375777386335302262430276412317836077190385640625 * 68024264064024699025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F02LogP3 * (q11EdgeS005G026082F02LogY ^ 2)) = N3.frac (188265379827318376287907583141261446938178851317432666877854102890561) (21411909930739430474120853994029873279348981345569729428561085233264697437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21411909930739430474120853994029873279348981345569729428561085233264697437890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21411909930739430474120853994029873279348981345569729428561085233264697437890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (188265379827318376287907583141261446938178851317432666877854102890561 : Int) * 21411909930739430474120853994029873279348981345569729428561085233264697437890625 = (188265379827318376287907583141261446938178851317432666877854102890561 : Int) * 21411909930739430474120853994029873279348981345569729428561085233264697437890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F02LogP3 * (q11EdgeS005G026082F02LogY ^ 2)) = q11EdgeS005G026082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F02LogY ^ 2) 3 q11EdgeS005G026082F02LogP3 q11EdgeS005G026082F02LogP4 q11EdgeS005G026082F02LogP3_exact hBridge19
theorem q11EdgeS005G026082F02LogP5_exact : (q11EdgeS005G026082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G026082F02LogP5 := by
  have hBridge1 : q11EdgeS005G026082F02LogP5 = N3.frac (22052766599224879884335116379666901349098075077342684318828593421304394700736980004049) (1456529415243731822647242771800843252284712638751318783647449845848408081282339649743635896494140625) := by simp only [q11EdgeS005G026082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F02LogP4 = N3.frac (188265379827318376287907583141261446938178851317432666877854102890561) (21411909930739430474120853994029873279348981345569729428561085233264697437890625) := by simp only [q11EdgeS005G026082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F02LogY = N3.frac (-342252247) (8247682345) := by simp only [q11EdgeS005G026082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-342252247 : Int) * (-342252247 : Int) * (68024264064024699025 : Int) = (117136600576549009 : Int) * 8247682345 * 8247682345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) = N3.frac (117136600576549009) (68024264064024699025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F02LogY ^ 2) = (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) := pow_two q11EdgeS005G026082F02LogY
  have hBridge10 : (q11EdgeS005G026082F02LogY ^ 2) = N3.frac (117136600576549009) (68024264064024699025) := hBridge9.trans hBridge8
  have hInt11 : (21411909930739430474120853994029873279348981345569729428561085233264697437890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1456529415243731822647242771800843252284712638751318783647449845848408081282339649743635896494140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (188265379827318376287907583141261446938178851317432666877854102890561 : Int) * (117136600576549009 : Int) * (1456529415243731822647242771800843252284712638751318783647449845848408081282339649743635896494140625 : Int) = (22052766599224879884335116379666901349098075077342684318828593421304394700736980004049 : Int) * 21411909930739430474120853994029873279348981345569729428561085233264697437890625 * 68024264064024699025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F02LogP4 * (q11EdgeS005G026082F02LogY ^ 2)) = N3.frac (22052766599224879884335116379666901349098075077342684318828593421304394700736980004049) (1456529415243731822647242771800843252284712638751318783647449845848408081282339649743635896494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1456529415243731822647242771800843252284712638751318783647449845848408081282339649743635896494140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1456529415243731822647242771800843252284712638751318783647449845848408081282339649743635896494140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22052766599224879884335116379666901349098075077342684318828593421304394700736980004049 : Int) * 1456529415243731822647242771800843252284712638751318783647449845848408081282339649743635896494140625 = (22052766599224879884335116379666901349098075077342684318828593421304394700736980004049 : Int) * 1456529415243731822647242771800843252284712638751318783647449845848408081282339649743635896494140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F02LogP4 * (q11EdgeS005G026082F02LogY ^ 2)) = q11EdgeS005G026082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F02LogY ^ 2) 4 q11EdgeS005G026082F02LogP4 q11EdgeS005G026082F02LogP5 q11EdgeS005G026082F02LogP4_exact hBridge19
theorem q11EdgeS005G026082F02LogP6_exact : (q11EdgeS005G026082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G026082F02LogP6 := by
  have hBridge1 : q11EdgeS005G026082F02LogP6 = N3.frac (2583186112741265793550813458775935929165381304027917305630420413574429938219315583997043484387266937441) (99079341559559095280996398143876714026689642171287209591659748185608483390110304051308152665654303010348406191650390625) := by simp only [q11EdgeS005G026082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F02LogP5 = N3.frac (22052766599224879884335116379666901349098075077342684318828593421304394700736980004049) (1456529415243731822647242771800843252284712638751318783647449845848408081282339649743635896494140625) := by simp only [q11EdgeS005G026082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F02LogY = N3.frac (-342252247) (8247682345) := by simp only [q11EdgeS005G026082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-342252247 : Int) * (-342252247 : Int) * (68024264064024699025 : Int) = (117136600576549009 : Int) * 8247682345 * 8247682345 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) = N3.frac (117136600576549009) (68024264064024699025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F02LogY ^ 2) = (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) := pow_two q11EdgeS005G026082F02LogY
  have hBridge10 : (q11EdgeS005G026082F02LogY ^ 2) = N3.frac (117136600576549009) (68024264064024699025) := hBridge9.trans hBridge8
  have hInt11 : (1456529415243731822647242771800843252284712638751318783647449845848408081282339649743635896494140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (99079341559559095280996398143876714026689642171287209591659748185608483390110304051308152665654303010348406191650390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22052766599224879884335116379666901349098075077342684318828593421304394700736980004049 : Int) * (117136600576549009 : Int) * (99079341559559095280996398143876714026689642171287209591659748185608483390110304051308152665654303010348406191650390625 : Int) = (2583186112741265793550813458775935929165381304027917305630420413574429938219315583997043484387266937441 : Int) * 1456529415243731822647242771800843252284712638751318783647449845848408081282339649743635896494140625 * 68024264064024699025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F02LogP5 * (q11EdgeS005G026082F02LogY ^ 2)) = N3.frac (2583186112741265793550813458775935929165381304027917305630420413574429938219315583997043484387266937441) (99079341559559095280996398143876714026689642171287209591659748185608483390110304051308152665654303010348406191650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (99079341559559095280996398143876714026689642171287209591659748185608483390110304051308152665654303010348406191650390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (99079341559559095280996398143876714026689642171287209591659748185608483390110304051308152665654303010348406191650390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2583186112741265793550813458775935929165381304027917305630420413574429938219315583997043484387266937441 : Int) * 99079341559559095280996398143876714026689642171287209591659748185608483390110304051308152665654303010348406191650390625 = (2583186112741265793550813458775935929165381304027917305630420413574429938219315583997043484387266937441 : Int) * 99079341559559095280996398143876714026689642171287209591659748185608483390110304051308152665654303010348406191650390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F02LogP5 * (q11EdgeS005G026082F02LogY ^ 2)) = q11EdgeS005G026082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F02LogY ^ 2) 5 q11EdgeS005G026082F02LogP5 q11EdgeS005G026082F02LogP6 q11EdgeS005G026082F02LogP5_exact hBridge19
def q11EdgeS005G026082F02LogPositive : QI := ⟨((2195065340993 : Rat) / 1099511627776), ((2195065340995 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082F02LogPositive_exact : logPos q11EdgeS005G026082F02LogArgument q11EdgeS005G026082F02LogK = q11EdgeS005G026082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G026082F02LogArgument q11EdgeS005G026082F02LogK q11EdgeS005G026082F02LogDown q11EdgeS005G026082F02LogUp q11EdgeS005G026082F02LogY q11EdgeS005G026082F02LogH0 q11EdgeS005G026082F02LogP6 q11EdgeS005G026082F02LogPositive
    q11EdgeS005G026082F02LogDown_exact q11EdgeS005G026082F02LogUp_exact q11EdgeS005G026082F02LogY_exact q11EdgeS005G026082F02LogH0_exact q11EdgeS005G026082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F02LogDown = N3.frac (3952715049) (4294967296) := by simp only [q11EdgeS005G026082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082F02LogUp = N3.frac (1011895052545) (1099511627776) := by simp only [q11EdgeS005G026082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082F02LogY = N3.frac (-342252247) (8247682345) := by simp only [q11EdgeS005G026082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G026082F02LogH0 = N3.frac (144279265634647084547349401263871473212831956892700467890218798520309692346208052889778980681017599716) (144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875) := by simp only [q11EdgeS005G026082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082F02LogP6 = N3.frac (2583186112741265793550813458775935929165381304027917305630420413574429938219315583997043484387266937441) (99079341559559095280996398143876714026689642171287209591659748185608483390110304051308152665654303010348406191650390625) := by simp only [q11EdgeS005G026082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (4294967296 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 4294967296 < (3952715049 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G026082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (8247682345 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-342252247 : Int) * 1 < (0 : Int) * 8247682345 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G026082F02LogY) = N3.frac (342252247) (8247682345) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-342252247) (8247682345))
  have hInt18 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1189286202364811181730671201819157196050119529058733862958238732989811800956420091258922886402674131847216796875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-342252247 : Int) * (144279265634647084547349401263871473212831956892700467890218798520309692346208052889778980681017599716 : Int) * (1189286202364811181730671201819157196050119529058733862958238732989811800956420091258922886402674131847216796875 : Int) = (-49379902858967845738329310476664651626292046479933873033378733115216267341368408031021699471447863749347561852 : Int) * 8247682345 * 144196412109129450442077034408283481976186551236380559581097534738992400046951625324619953752919921875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogH0) = N3.frac (-49379902858967845738329310476664651626292046479933873033378733115216267341368408031021699471447863749347561852) (1189286202364811181730671201819157196050119529058733862958238732989811800956420091258922886402674131847216796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1189286202364811181730671201819157196050119529058733862958238732989811800956420091258922886402674131847216796875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1189286202364811181730671201819157196050119529058733862958238732989811800956420091258922886402674131847216796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-49379902858967845738329310476664651626292046479933873033378733115216267341368408031021699471447863749347561852 : Int) * (1189286202364811181730671201819157196050119529058733862958238732989811800956420091258922886402674131847216796875 : Int) = (-98759805717935691476658620953329303252584092959867746066757466230432534682736816062043398942895727498695123704 : Int) * 1 * 1189286202364811181730671201819157196050119529058733862958238732989811800956420091258922886402674131847216796875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogH0)) = N3.frac (-98759805717935691476658620953329303252584092959867746066757466230432534682736816062043398942895727498695123704) (1189286202364811181730671201819157196050119529058733862958238732989811800956420091258922886402674131847216796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (99079341559559095280996398143876714026689642171287209591659748185608483390110304051308152665654303010348406191650390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (817174936135000316133246806979842744134542020530492984473446764357588871538838502326556224895081682811730902045763613170166015625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (342252247 : Int) * (2583186112741265793550813458775935929165381304027917305630420413574429938219315583997043484387266937441 : Int) * (817174936135000316133246806979842744134542020530492984473446764357588871538838502326556224895081682811730902045763613170166015625 : Int) = (884101251504893547467004014943905941284884585915344848582197138100517948099631937425105373888251527527990679927 : Int) * 8247682345 * 99079341559559095280996398143876714026689642171287209591659748185608483390110304051308152665654303010348406191650390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G026082F02LogY) * q11EdgeS005G026082F02LogP6) = N3.frac (884101251504893547467004014943905941284884585915344848582197138100517948099631937425105373888251527527990679927) (817174936135000316133246806979842744134542020530492984473446764357588871538838502326556224895081682811730902045763613170166015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (8247682345 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-342252247 : Int) * (-342252247 : Int) * (68024264064024699025 : Int) = (117136600576549009 : Int) * 8247682345 * 8247682345 := by decide +kernel
  have hBridge37 : (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) = N3.frac (117136600576549009) (68024264064024699025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G026082F02LogY ^ 2) = (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogY) := pow_two q11EdgeS005G026082F02LogY
  have hBridge39 : (q11EdgeS005G026082F02LogY ^ 2) = N3.frac (117136600576549009) (68024264064024699025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 68024264064024699025 - (117136600576549009 : Int) * 1) * (68024264064024699025 : Int) = (67907127463448150016 : Int) * 1 * 68024264064024699025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G026082F02LogY ^ 2)) = N3.frac (67907127463448150016) (68024264064024699025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (817174936135000316133246806979842744134542020530492984473446764357588871538838502326556224895081682811730902045763613170166015625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (68024264064024699025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (815767775096034581558896117246530145395910520431245949990394706391386359024751599310397748103380500677635790523387084800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (67907127463448150016 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (884101251504893547467004014943905941284884585915344848582197138100517948099631937425105373888251527527990679927 : Int) * 68024264064024699025 * (815767775096034581558896117246530145395910520431245949990394706391386359024751599310397748103380500677635790523387084800000000000 : Int) = (884101251504893547467004014943905941284884585915344848582197138100517948099631937425105373888251527527990679927 : Int) * 817174936135000316133246806979842744134542020530492984473446764357588871538838502326556224895081682811730902045763613170166015625 * (67907127463448150016 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G026082F02LogY) * q11EdgeS005G026082F02LogP6) / ((1 : Rat) - (q11EdgeS005G026082F02LogY ^ 2))) = N3.frac (884101251504893547467004014943905941284884585915344848582197138100517948099631937425105373888251527527990679927) (815767775096034581558896117246530145395910520431245949990394706391386359024751599310397748103380500677635790523387084800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (815767775096034581558896117246530145395910520431245949990394706391386359024751599310397748103380500677635790523387084800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (407883887548017290779448058623265072697955260215622974995197353195693179512375799655198874051690250338817895261693542400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (884101251504893547467004014943905941284884585915344848582197138100517948099631937425105373888251527527990679927 : Int) * (407883887548017290779448058623265072697955260215622974995197353195693179512375799655198874051690250338817895261693542400000000000 : Int) = (884101251504893547467004014943905941284884585915344848582197138100517948099631937425105373888251527527990679927 : Int) * 1 * 815767775096034581558896117246530145395910520431245949990394706391386359024751599310397748103380500677635790523387084800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G026082F02LogY) * q11EdgeS005G026082F02LogP6) / ((1 : Rat) - (q11EdgeS005G026082F02LogY ^ 2)))) = N3.frac (884101251504893547467004014943905941284884585915344848582197138100517948099631937425105373888251527527990679927) (407883887548017290779448058623265072697955260215622974995197353195693179512375799655198874051690250338817895261693542400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G026082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G026082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G026082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G026082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1011895052545 : Int) * 4294967296 - (3952715049 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 4294967296 := by decide +kernel
  have hBridge71 : (q11EdgeS005G026082F02LogUp - q11EdgeS005G026082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1011895052544 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3952715049 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 4294967296 * (1011895052544 : Int) = (1 : Int) * 1099511627776 * (3952715049 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082F02LogUp - q11EdgeS005G026082F02LogDown) / q11EdgeS005G026082F02LogDown) = N3.frac (1) (1011895052544) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1189286202364811181730671201819157196050119529058733862958238732989811800956420091258922886402674131847216796875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (407883887548017290779448058623265072697955260215622974995197353195693179512375799655198874051690250338817895261693542400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (99704950289515337746087303219020351103944619163818949443270464114502777214136306582381946990413172305044374397302865920000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-98759805717935691476658620953329303252584092959867746066757466230432534682736816062043398942895727498695123704 : Int) * 407883887548017290779448058623265072697955260215622974995197353195693179512375799655198874051690250338817895261693542400000000000 - (884101251504893547467004014943905941284884585915344848582197138100517948099631937425105373888251527527990679927 : Int) * 1189286202364811181730671201819157196050119529058733862958238732989811800956420091258922886402674131847216796875) * (99704950289515337746087303219020351103944619163818949443270464114502777214136306582381946990413172305044374397302865920000000000 : Int) = (-8279623105127450135687897817292214312666390007594161436402807895571458737230985651870999495089008693792371684916981473038548401 : Int) * 1189286202364811181730671201819157196050119529058733862958238732989811800956420091258922886402674131847216796875 * 407883887548017290779448058623265072697955260215622974995197353195693179512375799655198874051690250338817895261693542400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F02LogY) * q11EdgeS005G026082F02LogP6) / ((1 : Rat) - (q11EdgeS005G026082F02LogY ^ 2))))) = N3.frac (-8279623105127450135687897817292214312666390007594161436402807895571458737230985651870999495089008693792371684916981473038548401) (99704950289515337746087303219020351103944619163818949443270464114502777214136306582381946990413172305044374397302865920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G026082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (99704950289515337746087303219020351103944619163818949443270464114502777214136306582381946990413172305044374397302865920000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (4868405775855241100883169102491228081247295857608347140784690630590955918658999344842868505391268178957244843618304000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-8279623105127450135687897817292214312666390007594161436402807895571458737230985651870999495089008693792371684916981473038548401 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 99704950289515337746087303219020351103944619163818949443270464114502777214136306582381946990413172305044374397302865920000000000) * (4868405775855241100883169102491228081247295857608347140784690630590955918658999344842868505391268178957244843618304000000000000000000000 : Int) = (9719286740137389031321475661060291260960413124838172314250202979069570917883148583522244511226094867468742142441840033080986662231728179 : Int) * 99704950289515337746087303219020351103944619163818949443270464114502777214136306582381946990413172305044374397302865920000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F02LogY) * q11EdgeS005G026082F02LogP6) / ((1 : Rat) - (q11EdgeS005G026082F02LogY ^ 2))))) + ((q11EdgeS005G026082F02LogK : Rat) * L2.lo)) = N3.frac (9719286740137389031321475661060291260960413124838172314250202979069570917883148583522244511226094867468742142441840033080986662231728179) (4868405775855241100883169102491228081247295857608347140784690630590955918658999344842868505391268178957244843618304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1189286202364811181730671201819157196050119529058733862958238732989811800956420091258922886402674131847216796875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (407883887548017290779448058623265072697955260215622974995197353195693179512375799655198874051690250338817895261693542400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (4486722763028190198573928644855915799677507862371852724947170885152624974636133796207187614568592753726996847878628966400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-98759805717935691476658620953329303252584092959867746066757466230432534682736816062043398942895727498695123704 : Int) * 407883887548017290779448058623265072697955260215622974995197353195693179512375799655198874051690250338817895261693542400000000000 + (884101251504893547467004014943905941284884585915344848582197138100517948099631937425105373888251527527990679927 : Int) * 1189286202364811181730671201819157196050119529058733862958238732989811800956420091258922886402674131847216796875) * (4486722763028190198573928644855915799677507862371852724947170885152624974636133796207187614568592753726996847878628966400000000000 : Int) = (-372583039730735236655727868670491599795899221575806556370665465163128974367057316122800119087102767868338500279730560670939719651 : Int) * 1189286202364811181730671201819157196050119529058733862958238732989811800956420091258922886402674131847216796875 * 407883887548017290779448058623265072697955260215622974995197353195693179512375799655198874051690250338817895261693542400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F02LogY) * q11EdgeS005G026082F02LogP6) / ((1 : Rat) - (q11EdgeS005G026082F02LogY ^ 2))))) = N3.frac (-372583039730735236655727868670491599795899221575806556370665465163128974367057316122800119087102767868338500279730560670939719651) (4486722763028190198573928644855915799677507862371852724947170885152624974636133796207187614568592753726996847878628966400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4486722763028190198573928644855915799677507862371852724947170885152624974636133796207187614568592753726996847878628966400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1011895052544 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (4486722763028190198573928644855915799677507862371852724947170885152624974636133796207187614568592753726996847878628966400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-372583039730735236655727868670491599795899221575806556370665465163128974367057316122800119087102767868338500279730560670939719651 : Int) * 1011895052544 + (1 : Int) * 4486722763028190198573928644855915799677507862371852724947170885152624974636133796207187614568592753726996847878628966400000000000) * (4486722763028190198573928644855915799677507862371852724947170885152624974636133796207187614568592753726996847878628966400000000000 : Int) = (-372583039726301256321751391338244772111921534194453844778479541895270136544182560926356815429815954270000472082483175070939719651 : Int) * 4486722763028190198573928644855915799677507862371852724947170885152624974636133796207187614568592753726996847878628966400000000000 * 1011895052544 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F02LogY) * q11EdgeS005G026082F02LogP6) / ((1 : Rat) - (q11EdgeS005G026082F02LogY ^ 2))))) + ((q11EdgeS005G026082F02LogUp - q11EdgeS005G026082F02LogDown) / q11EdgeS005G026082F02LogDown)) = N3.frac (-372583039726301256321751391338244772111921534194453844778479541895270136544182560926356815429815954270000472082483175070939719651) (4486722763028190198573928644855915799677507862371852724947170885152624974636133796207187614568592753726996847878628966400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G026082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4486722763028190198573928644855915799677507862371852724947170885152624974636133796207187614568592753726996847878628966400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (43815651982697169907948521922421052731225662718475124267062215675318603267930994103585816548521413610615203592564736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-372583039726301256321751391338244772111921534194453844778479541895270136544182560926356815429815954270000472082483175070939719651 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 4486722763028190198573928644855915799677507862371852724947170885152624974636133796207187614568592753726996847878628966400000000000) * (43815651982697169907948521922421052731225662718475124267062215675318603267930994103585816548521413610615203592564736000000000000000000000 : Int) = (87473580661279802061167345194942908873583052128249128633512367211944117409444951568724575960147137384750689209539907655902473211429654069 : Int) * 4486722763028190198573928644855915799677507862371852724947170885152624974636133796207187614568592753726996847878628966400000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F02LogY) * q11EdgeS005G026082F02LogP6) / ((1 : Rat) - (q11EdgeS005G026082F02LogY ^ 2))))) + ((q11EdgeS005G026082F02LogUp - q11EdgeS005G026082F02LogDown) / q11EdgeS005G026082F02LogDown)) + ((q11EdgeS005G026082F02LogK : Rat) * L2.hi)) = N3.frac (87473580661279802061167345194942908873583052128249128633512367211944117409444951568724575960147137384750689209539907655902473211429654069) (43815651982697169907948521922421052731225662718475124267062215675318603267930994103585816548521413610615203592564736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4868405775855241100883169102491228081247295857608347140784690630590955918658999344842868505391268178957244843618304000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2195065340993 : Int) * 4868405775855241100883169102491228081247295857608347140784690630590955918658999344842868505391268178957244843618304000000000000000000000 ≤ (9719286740137389031321475661060291260960413124838172314250202979069570917883148583522244511226094867468742142441840033080986662231728179 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (9719286740137389031321475661060291260960413124838172314250202979069570917883148583522244511226094867468742142441840033080986662231728179 : Int) * 1099511627776 < ((2195065340993 : Int)+1) * 4868405775855241100883169102491228081247295857608347140784690630590955918658999344842868505391268178957244843618304000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F02LogY) * q11EdgeS005G026082F02LogP6) / ((1 : Rat) - (q11EdgeS005G026082F02LogY ^ 2))))) + ((q11EdgeS005G026082F02LogK : Rat) * L2.lo))) = N3.frac (2195065340993) 1099511627776 := root129_rdn_cert (2195065340993 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (43815651982697169907948521922421052731225662718475124267062215675318603267930994103585816548521413610615203592564736000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2195065340995 : Int)-1) * 43815651982697169907948521922421052731225662718475124267062215675318603267930994103585816548521413610615203592564736000000000000000000000 < (87473580661279802061167345194942908873583052128249128633512367211944117409444951568724575960147137384750689209539907655902473211429654069 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (87473580661279802061167345194942908873583052128249128633512367211944117409444951568724575960147137384750689209539907655902473211429654069 : Int) * 1099511627776 ≤ (2195065340995 : Int) * 43815651982697169907948521922421052731225662718475124267062215675318603267930994103585816548521413610615203592564736000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F02LogY) * q11EdgeS005G026082F02LogP6) / ((1 : Rat) - (q11EdgeS005G026082F02LogY ^ 2))))) + ((q11EdgeS005G026082F02LogUp - q11EdgeS005G026082F02LogDown) / q11EdgeS005G026082F02LogDown)) + ((q11EdgeS005G026082F02LogK : Rat) * L2.hi))) = N3.frac (2195065340995) 1099511627776 := root129_rup_cert (2195065340995 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G026082F02LogPositive.lo = N3.frac (2195065340993) (1099511627776) := by simp only [q11EdgeS005G026082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G026082F02LogPositive.hi = N3.frac (2195065340995) (1099511627776) := by simp only [q11EdgeS005G026082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2195065340993 : Int) * 1099511627776 = (2195065340993 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F02LogY) * q11EdgeS005G026082F02LogP6) / ((1 : Rat) - (q11EdgeS005G026082F02LogY ^ 2))))) + ((q11EdgeS005G026082F02LogK : Rat) * L2.lo))) = q11EdgeS005G026082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2195065340995 : Int) * 1099511627776 = (2195065340995 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G026082F02LogY * q11EdgeS005G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F02LogY) * q11EdgeS005G026082F02LogP6) / ((1 : Rat) - (q11EdgeS005G026082F02LogY ^ 2))))) + ((q11EdgeS005G026082F02LogUp - q11EdgeS005G026082F02LogDown) / q11EdgeS005G026082F02LogDown)) + ((q11EdgeS005G026082F02LogK : Rat) * L2.hi))) = q11EdgeS005G026082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G026082F02LogValue : QI := ⟨((2195065340993 : Rat) / 1099511627776), ((2195065340995 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082F02LogValue_exact : logI q11EdgeS005G026082F02LogArgument = q11EdgeS005G026082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G026082F02LogArgument q11EdgeS005G026082F02LogK q11EdgeS005G026082F02LogPositive q11EdgeS005G026082F02LogValue q11EdgeS005G026082F02LogK_exact q11EdgeS005G026082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F02LogArgument = N3.frac (1027198660379600462355319124471001980705504921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 139517540416232055270338490418914648025000000 < (1027198660379600462355319124471001980705504921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G026082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082F02LogPositive.lo = N3.frac (2195065340993) (1099511627776) := by simp only [q11EdgeS005G026082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G026082F02LogPositive.hi = N3.frac (2195065340995) (1099511627776) := by simp only [q11EdgeS005G026082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G026082F02LogValue.lo = N3.frac (2195065340993) (1099511627776) := by simp only [q11EdgeS005G026082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G026082F02LogValue.hi = N3.frac (2195065340995) (1099511627776) := by simp only [q11EdgeS005G026082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2195065340993 : Int) * 1099511627776 = (2195065340993 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082F02LogPositive.lo = q11EdgeS005G026082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2195065340995 : Int) * 1099511627776 = (2195065340995 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G026082F02LogPositive.hi = q11EdgeS005G026082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G026082F02AtanMagnitude : Rat := ((30951010330995850411589 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082F02AtanReduced : Rat := ((8320674243725000000000 : Rat) / 30951010330995850411589)
def q11EdgeS005G026082F02AtanRatio : Rat := ((2331686643904149588411 : Rat) / 132124715567708401646356)
def q11EdgeS005G026082F02AtanDown : Rat := ((9701881159 : Rat) / 549755813888)
def q11EdgeS005G026082F02AtanUp : Rat := ((19403762319 : Rat) / 1099511627776)
def q11EdgeS005G026082F02AtanIndex : Nat := 1
theorem q11EdgeS005G026082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G026082F02AtanArgument = q11EdgeS005G026082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G026082F02AtanArgument = N3.frac (30951010330995850411589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8320674243725000000000 ≤ (30951010330995850411589 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G026082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G026082F02AtanMagnitude = N3.frac (30951010330995850411589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30951010330995850411589 : Int) * 8320674243725000000000 = (30951010330995850411589 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082F02AtanArgument = q11EdgeS005G026082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G026082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082F02AtanMagnitude = q11EdgeS005G026082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G026082F02AtanMagnitude = N3.frac (30951010330995850411589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8320674243725000000000 < (30951010330995850411589 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G026082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30951010330995850411589 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (30951010330995850411589 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8320674243725000000000 * (30951010330995850411589 : Int) = (8320674243725000000000 : Int) * 1 * (30951010330995850411589 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G026082F02AtanMagnitude) = N3.frac (8320674243725000000000) (30951010330995850411589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G026082F02AtanReduced = N3.frac (8320674243725000000000) (30951010330995850411589) := by simp only [q11EdgeS005G026082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (30951010330995850411589 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (30951010330995850411589 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8320674243725000000000 : Int) * 30951010330995850411589 = (8320674243725000000000 : Int) * 30951010330995850411589 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G026082F02AtanMagnitude) = q11EdgeS005G026082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G026082F02AtanIndex_exact : atIdx q11EdgeS005G026082F02AtanReduced = q11EdgeS005G026082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G026082F02AtanReduced = N3.frac (8320674243725000000000) (30951010330995850411589) := by simp only [q11EdgeS005G026082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (30951010330995850411589 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 30951010330995850411589 ≤ (8320674243725000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (30951010330995850411589 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (8320674243725000000000 : Int) * 8 < (3 : Int) * 30951010330995850411589 := by decide +kernel
  have hBridge25 : q11EdgeS005G026082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G026082F02AtanIndex]
theorem q11EdgeS005G026082F02AtanRatio_exact : (q11EdgeS005G026082F02AtanReduced - (q11EdgeS005G026082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082F02AtanReduced * ((q11EdgeS005G026082F02AtanIndex : Rat) / 4)) = q11EdgeS005G026082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G026082F02AtanReduced = N3.frac (8320674243725000000000) (30951010330995850411589) := by simp only [q11EdgeS005G026082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G026082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G026082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G026082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G026082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30951010330995850411589 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (123804041323983401646356 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8320674243725000000000 : Int) * 4 - (1 : Int) * 30951010330995850411589) * (123804041323983401646356 : Int) = (2331686643904149588411 : Int) * 30951010330995850411589 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082F02AtanReduced - ((q11EdgeS005G026082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2331686643904149588411) (123804041323983401646356) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30951010330995850411589 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30951010330995850411589 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8320674243725000000000 : Int) * (1 : Int) * (30951010330995850411589 : Int) = (2080168560931250000000 : Int) * 30951010330995850411589 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082F02AtanReduced * ((q11EdgeS005G026082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2080168560931250000000) (30951010330995850411589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (30951010330995850411589 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30951010330995850411589 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 30951010330995850411589 + (2080168560931250000000 : Int) * 1) * (30951010330995850411589 : Int) = (33031178891927100411589 : Int) * 1 * 30951010330995850411589 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G026082F02AtanReduced * ((q11EdgeS005G026082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (33031178891927100411589) (30951010330995850411589) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (123804041323983401646356 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (30951010330995850411589 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (132124715567708401646356 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (33031178891927100411589 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2331686643904149588411 : Int) * 30951010330995850411589 * (132124715567708401646356 : Int) = (2331686643904149588411 : Int) * 123804041323983401646356 * (33031178891927100411589 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G026082F02AtanReduced - ((q11EdgeS005G026082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082F02AtanReduced * ((q11EdgeS005G026082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2331686643904149588411) (132124715567708401646356) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G026082F02AtanRatio = N3.frac (2331686643904149588411) (132124715567708401646356) := by simp only [q11EdgeS005G026082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (132124715567708401646356 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (132124715567708401646356 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2331686643904149588411 : Int) * 132124715567708401646356 = (2331686643904149588411 : Int) * 132124715567708401646356 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082F02AtanReduced - ((q11EdgeS005G026082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082F02AtanReduced * ((q11EdgeS005G026082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082F02AtanDown_exact : rdn q11EdgeS005G026082F02AtanRatio = q11EdgeS005G026082F02AtanDown := by
  have hBridge1 : q11EdgeS005G026082F02AtanRatio = N3.frac (2331686643904149588411) (132124715567708401646356) := by simp only [q11EdgeS005G026082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (132124715567708401646356 : Nat) := by decide +kernel
  have hInt3 : (19403762318 : Int) * 132124715567708401646356 ≤ (2331686643904149588411 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2331686643904149588411 : Int) * 1099511627776 < ((19403762318 : Int)+1) * 132124715567708401646356 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G026082F02AtanRatio) = N3.frac (19403762318) 1099511627776 := root129_rdn_cert (19403762318 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082F02AtanDown = N3.frac (9701881159) (549755813888) := by simp only [q11EdgeS005G026082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (19403762318 : Int) * 549755813888 = (9701881159 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G026082F02AtanRatio) = q11EdgeS005G026082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G026082F02AtanUp_exact : rup q11EdgeS005G026082F02AtanRatio = q11EdgeS005G026082F02AtanUp := by
  have hBridge1 : q11EdgeS005G026082F02AtanRatio = N3.frac (2331686643904149588411) (132124715567708401646356) := by simp only [q11EdgeS005G026082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (132124715567708401646356 : Nat) := by decide +kernel
  have hInt3 : ((19403762319 : Int)-1) * 132124715567708401646356 < (2331686643904149588411 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (2331686643904149588411 : Int) * 1099511627776 ≤ (19403762319 : Int) * 132124715567708401646356 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G026082F02AtanRatio) = N3.frac (19403762319) 1099511627776 := root129_rup_cert (19403762319 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082F02AtanUp = N3.frac (19403762319) (1099511627776) := by simp only [q11EdgeS005G026082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (19403762319 : Int) * 1099511627776 = (19403762319 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G026082F02AtanRatio) = q11EdgeS005G026082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G026082F02AtanH0 : Rat := ((8736881969079789391292607156326139679625954462093140009188694318535169558169668213344519237752189686026653835225837737717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G026082F02AtanH1 : Rat := ((9635172365865019913462720066806558033500700002672341067177559135198657240428625634028974305460603 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G026082F02AtanH2 : Rat := ((19127385954875557239343040665340599238455299931183840043923060179151434517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G026082F02AtanH3 : Rat := ((9040851444042133378029673102248214473918874995679 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G026082F02AtanH4 : Rat := ((3323698865458019997792455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G026082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082F02AtanP1 : Rat := ((94126498023359183281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G026082F02AtanP2 : Rat := ((8859797630141440237307011319555349924961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G026082F02AtanP3 : Rat := ((833941724120870650889041278812666616880976794899253595777041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G026082F02AtanP4 : Rat := ((78496014047059880658578598283488787514673730091203949298760068806272188330851521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G026082F02AtanP5 : Rat := ((7388554911042156541643159425659335253270448409745976489378198916594209395669401959296768145836620401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G026082F02AtanP6 : Rat := ((695458799229690333981428147766740238322169462148826795599815313034109315711456941759677136336428067491045851028582715681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G026082F02AtanH6_exact : hsum (-q11EdgeS005G026082F02AtanDown ^ 2) 6 0 = q11EdgeS005G026082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G026082F02AtanDown = N3.frac (9701881159) (549755813888) := by simp only [q11EdgeS005G026082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9701881159 : Int) * (9701881159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94126498023359183281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F02AtanDown ^ 2) = (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) := pow_two q11EdgeS005G026082F02AtanDown
  have hBridge8 : (q11EdgeS005G026082F02AtanDown ^ 2) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F02AtanDown ^ 2)) = N3.frac (-94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G026082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G026082F02AtanH5_exact : hsum (-q11EdgeS005G026082F02AtanDown ^ 2) 5 1 = q11EdgeS005G026082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G026082F02AtanDown = N3.frac (9701881159) (549755813888) := by simp only [q11EdgeS005G026082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9701881159 : Int) * (9701881159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94126498023359183281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F02AtanDown ^ 2) = (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) := pow_two q11EdgeS005G026082F02AtanDown
  have hBridge8 : (q11EdgeS005G026082F02AtanDown ^ 2) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F02AtanDown ^ 2)) = N3.frac (-94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-94126498023359183281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH6)) = q11EdgeS005G026082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F02AtanDown ^ 2) 5 0 q11EdgeS005G026082F02AtanH6 q11EdgeS005G026082F02AtanH5 q11EdgeS005G026082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5e43431faae91b21 : q11EdgeS005G026082F02AtanH4 = N3.frac (3323698865458019997792455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F02AtanH4_exact : hsum (-q11EdgeS005G026082F02AtanDown ^ 2) 4 2 = q11EdgeS005G026082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G026082F02AtanDown = N3.frac (9701881159) (549755813888) := by simp only [q11EdgeS005G026082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9701881159 : Int) * (9701881159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94126498023359183281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F02AtanDown ^ 2) = (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) := pow_two q11EdgeS005G026082F02AtanDown
  have hBridge8 : (q11EdgeS005G026082F02AtanDown ^ 2) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F02AtanDown ^ 2)) = N3.frac (-94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F02AtanH4 = N3.frac (3323698865458019997792455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5e43431faae91b21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-94126498023359183281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-94126498023359183281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH5) = N3.frac (-94126498023359183281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-94126498023359183281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323698865458019997792455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH5)) = N3.frac (3323698865458019997792455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323698865458019997792455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323698865458019997792455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH5)) = q11EdgeS005G026082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F02AtanDown ^ 2) 4 1 q11EdgeS005G026082F02AtanH5 q11EdgeS005G026082F02AtanH4 q11EdgeS005G026082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b3b9ed55fd9e72eb : q11EdgeS005G026082F02AtanH3 = N3.frac (9040851444042133378029673102248214473918874995679) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F02AtanH3_exact : hsum (-q11EdgeS005G026082F02AtanDown ^ 2) 3 3 = q11EdgeS005G026082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G026082F02AtanDown = N3.frac (9701881159) (549755813888) := by simp only [q11EdgeS005G026082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9701881159 : Int) * (9701881159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94126498023359183281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F02AtanDown ^ 2) = (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) := pow_two q11EdgeS005G026082F02AtanDown
  have hBridge8 : (q11EdgeS005G026082F02AtanDown ^ 2) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F02AtanDown ^ 2)) = N3.frac (-94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F02AtanH3 = N3.frac (9040851444042133378029673102248214473918874995679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3b9ed55fd9e72eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F02AtanH4 = N3.frac (3323698865458019997792455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5e43431faae91b21
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-94126498023359183281 : Int) * (3323698865458019997792455 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-312848134689775479375257169112387171743944855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH4) = N3.frac (-312848134689775479375257169112387171743944855) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-312848134689775479375257169112387171743944855 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040851444042133378029673102248214473918874995679 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH4)) = N3.frac (9040851444042133378029673102248214473918874995679) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040851444042133378029673102248214473918874995679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040851444042133378029673102248214473918874995679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH4)) = q11EdgeS005G026082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F02AtanDown ^ 2) 3 2 q11EdgeS005G026082F02AtanH4 q11EdgeS005G026082F02AtanH3 q11EdgeS005G026082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_44bcbe42fbfa5253 : q11EdgeS005G026082F02AtanH2 = N3.frac (19127385954875557239343040665340599238455299931183840043923060179151434517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F02AtanH2_exact : hsum (-q11EdgeS005G026082F02AtanDown ^ 2) 2 4 = q11EdgeS005G026082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G026082F02AtanDown = N3.frac (9701881159) (549755813888) := by simp only [q11EdgeS005G026082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9701881159 : Int) * (9701881159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94126498023359183281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F02AtanDown ^ 2) = (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) := pow_two q11EdgeS005G026082F02AtanDown
  have hBridge8 : (q11EdgeS005G026082F02AtanDown ^ 2) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F02AtanDown ^ 2)) = N3.frac (-94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F02AtanH2 = N3.frac (19127385954875557239343040665340599238455299931183840043923060179151434517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_44bcbe42fbfa5253
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F02AtanH3 = N3.frac (9040851444042133378029673102248214473918874995679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b3b9ed55fd9e72eb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-94126498023359183281 : Int) * (9040851444042133378029673102248214473918874995679 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-850983685577115885220516978263063147834827934494297397491393844042799 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH3) = N3.frac (-850983685577115885220516978263063147834827934494297397491393844042799) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-850983685577115885220516978263063147834827934494297397491393844042799 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19127385954875557239343040665340599238455299931183840043923060179151434517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH3)) = N3.frac (19127385954875557239343040665340599238455299931183840043923060179151434517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19127385954875557239343040665340599238455299931183840043923060179151434517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19127385954875557239343040665340599238455299931183840043923060179151434517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH3)) = q11EdgeS005G026082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F02AtanDown ^ 2) 2 3 q11EdgeS005G026082F02AtanH3 q11EdgeS005G026082F02AtanH2 q11EdgeS005G026082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_531f6fe58749e816 : q11EdgeS005G026082F02AtanH1 = N3.frac (9635172365865019913462720066806558033500700002672341067177559135198657240428625634028974305460603) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F02AtanH1_exact : hsum (-q11EdgeS005G026082F02AtanDown ^ 2) 1 5 = q11EdgeS005G026082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G026082F02AtanDown = N3.frac (9701881159) (549755813888) := by simp only [q11EdgeS005G026082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9701881159 : Int) * (9701881159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94126498023359183281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F02AtanDown ^ 2) = (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) := pow_two q11EdgeS005G026082F02AtanDown
  have hBridge8 : (q11EdgeS005G026082F02AtanDown ^ 2) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F02AtanDown ^ 2)) = N3.frac (-94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F02AtanH1 = N3.frac (9635172365865019913462720066806558033500700002672341067177559135198657240428625634028974305460603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_531f6fe58749e816
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F02AtanH2 = N3.frac (19127385954875557239343040665340599238455299931183840043923060179151434517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_44bcbe42fbfa5253
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-94126498023359183281 : Int) * (19127385954875557239343040665340599238455299931183840043923060179151434517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1800393856273622342944271575600921054470791553963422231944993842998162995748722519936672710277 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH2) = N3.frac (-1800393856273622342944271575600921054470791553963422231944993842998162995748722519936672710277) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1800393856273622342944271575600921054470791553963422231944993842998162995748722519936672710277 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635172365865019913462720066806558033500700002672341067177559135198657240428625634028974305460603 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH2)) = N3.frac (9635172365865019913462720066806558033500700002672341067177559135198657240428625634028974305460603) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635172365865019913462720066806558033500700002672341067177559135198657240428625634028974305460603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635172365865019913462720066806558033500700002672341067177559135198657240428625634028974305460603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH2)) = q11EdgeS005G026082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F02AtanDown ^ 2) 1 4 q11EdgeS005G026082F02AtanH2 q11EdgeS005G026082F02AtanH1 q11EdgeS005G026082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_62c6e0c29bc482a9 : q11EdgeS005G026082F02AtanH0 = N3.frac (8736881969079789391292607156326139679625954462093140009188694318535169558169668213344519237752189686026653835225837737717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F02AtanH0_exact : hsum (-q11EdgeS005G026082F02AtanDown ^ 2) 0 6 = q11EdgeS005G026082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G026082F02AtanDown = N3.frac (9701881159) (549755813888) := by simp only [q11EdgeS005G026082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9701881159 : Int) * (9701881159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94126498023359183281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F02AtanDown ^ 2) = (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) := pow_two q11EdgeS005G026082F02AtanDown
  have hBridge8 : (q11EdgeS005G026082F02AtanDown ^ 2) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F02AtanDown ^ 2)) = N3.frac (-94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F02AtanH0 = N3.frac (8736881969079789391292607156326139679625954462093140009188694318535169558169668213344519237752189686026653835225837737717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_62c6e0c29bc482a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F02AtanH1 = N3.frac (9635172365865019913462720066806558033500700002672341067177559135198657240428625634028974305460603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_531f6fe58749e816
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-94126498023359183281 : Int) * (9635172365865019913462720066806558033500700002672341067177559135198657240428625634028974305460603 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-906925032650318822392776281708117788528518525277443895519226790361701877553211842708446931089206478623987904601778443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH1) = N3.frac (-906925032650318822392776281708117788528518525277443895519226790361701877553211842708446931089206478623987904601778443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-906925032650318822392776281708117788528518525277443895519226790361701877553211842708446931089206478623987904601778443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736881969079789391292607156326139679625954462093140009188694318535169558169668213344519237752189686026653835225837737717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH1)) = N3.frac (8736881969079789391292607156326139679625954462093140009188694318535169558169668213344519237752189686026653835225837737717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736881969079789391292607156326139679625954462093140009188694318535169558169668213344519237752189686026653835225837737717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736881969079789391292607156326139679625954462093140009188694318535169558169668213344519237752189686026653835225837737717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082F02AtanDown ^ 2)) * q11EdgeS005G026082F02AtanH1)) = q11EdgeS005G026082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F02AtanDown ^ 2) 0 5 q11EdgeS005G026082F02AtanH1 q11EdgeS005G026082F02AtanH0 q11EdgeS005G026082F02AtanH1_exact hBridge33
theorem q11EdgeS005G026082F02AtanP0_exact : (q11EdgeS005G026082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G026082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bf37c1101d1852a4 : q11EdgeS005G026082F02AtanP1 = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F02AtanP1_exact : (q11EdgeS005G026082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G026082F02AtanP1 = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bf37c1101d1852a4
  have hBridge2 : q11EdgeS005G026082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F02AtanDown = N3.frac (9701881159) (549755813888) := by simp only [q11EdgeS005G026082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9701881159 : Int) * (9701881159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94126498023359183281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F02AtanDown ^ 2) = (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) := pow_two q11EdgeS005G026082F02AtanDown
  have hBridge10 : (q11EdgeS005G026082F02AtanDown ^ 2) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (94126498023359183281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94126498023359183281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F02AtanP0 * (q11EdgeS005G026082F02AtanDown ^ 2)) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94126498023359183281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (94126498023359183281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F02AtanP0 * (q11EdgeS005G026082F02AtanDown ^ 2)) = q11EdgeS005G026082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F02AtanDown ^ 2) 0 q11EdgeS005G026082F02AtanP0 q11EdgeS005G026082F02AtanP1 q11EdgeS005G026082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7ea3dd8a28c945d0 : q11EdgeS005G026082F02AtanP2 = N3.frac (8859797630141440237307011319555349924961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F02AtanP2_exact : (q11EdgeS005G026082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G026082F02AtanP2 = N3.frac (8859797630141440237307011319555349924961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7ea3dd8a28c945d0
  have hBridge2 : q11EdgeS005G026082F02AtanP1 = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bf37c1101d1852a4
  have hBridge3 : q11EdgeS005G026082F02AtanDown = N3.frac (9701881159) (549755813888) := by simp only [q11EdgeS005G026082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9701881159 : Int) * (9701881159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94126498023359183281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F02AtanDown ^ 2) = (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) := pow_two q11EdgeS005G026082F02AtanDown
  have hBridge10 : (q11EdgeS005G026082F02AtanDown ^ 2) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94126498023359183281 : Int) * (94126498023359183281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (8859797630141440237307011319555349924961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F02AtanP1 * (q11EdgeS005G026082F02AtanDown ^ 2)) = N3.frac (8859797630141440237307011319555349924961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8859797630141440237307011319555349924961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (8859797630141440237307011319555349924961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F02AtanP1 * (q11EdgeS005G026082F02AtanDown ^ 2)) = q11EdgeS005G026082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F02AtanDown ^ 2) 1 q11EdgeS005G026082F02AtanP1 q11EdgeS005G026082F02AtanP2 q11EdgeS005G026082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_37755817b161860e : q11EdgeS005G026082F02AtanP3 = N3.frac (833941724120870650889041278812666616880976794899253595777041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F02AtanP3_exact : (q11EdgeS005G026082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G026082F02AtanP3 = N3.frac (833941724120870650889041278812666616880976794899253595777041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_37755817b161860e
  have hBridge2 : q11EdgeS005G026082F02AtanP2 = N3.frac (8859797630141440237307011319555349924961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7ea3dd8a28c945d0
  have hBridge3 : q11EdgeS005G026082F02AtanDown = N3.frac (9701881159) (549755813888) := by simp only [q11EdgeS005G026082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9701881159 : Int) * (9701881159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94126498023359183281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F02AtanDown ^ 2) = (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) := pow_two q11EdgeS005G026082F02AtanDown
  have hBridge10 : (q11EdgeS005G026082F02AtanDown ^ 2) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8859797630141440237307011319555349924961 : Int) * (94126498023359183281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (833941724120870650889041278812666616880976794899253595777041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F02AtanP2 * (q11EdgeS005G026082F02AtanDown ^ 2)) = N3.frac (833941724120870650889041278812666616880976794899253595777041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (833941724120870650889041278812666616880976794899253595777041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (833941724120870650889041278812666616880976794899253595777041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F02AtanP2 * (q11EdgeS005G026082F02AtanDown ^ 2)) = q11EdgeS005G026082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F02AtanDown ^ 2) 2 q11EdgeS005G026082F02AtanP2 q11EdgeS005G026082F02AtanP3 q11EdgeS005G026082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_135aacf618c66d69 : q11EdgeS005G026082F02AtanP4 = N3.frac (78496014047059880658578598283488787514673730091203949298760068806272188330851521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F02AtanP4_exact : (q11EdgeS005G026082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G026082F02AtanP4 = N3.frac (78496014047059880658578598283488787514673730091203949298760068806272188330851521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_135aacf618c66d69
  have hBridge2 : q11EdgeS005G026082F02AtanP3 = N3.frac (833941724120870650889041278812666616880976794899253595777041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_37755817b161860e
  have hBridge3 : q11EdgeS005G026082F02AtanDown = N3.frac (9701881159) (549755813888) := by simp only [q11EdgeS005G026082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9701881159 : Int) * (9701881159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94126498023359183281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F02AtanDown ^ 2) = (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) := pow_two q11EdgeS005G026082F02AtanDown
  have hBridge10 : (q11EdgeS005G026082F02AtanDown ^ 2) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (833941724120870650889041278812666616880976794899253595777041 : Int) * (94126498023359183281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (78496014047059880658578598283488787514673730091203949298760068806272188330851521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F02AtanP3 * (q11EdgeS005G026082F02AtanDown ^ 2)) = N3.frac (78496014047059880658578598283488787514673730091203949298760068806272188330851521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78496014047059880658578598283488787514673730091203949298760068806272188330851521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (78496014047059880658578598283488787514673730091203949298760068806272188330851521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F02AtanP3 * (q11EdgeS005G026082F02AtanDown ^ 2)) = q11EdgeS005G026082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F02AtanDown ^ 2) 3 q11EdgeS005G026082F02AtanP3 q11EdgeS005G026082F02AtanP4 q11EdgeS005G026082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a05fa624d627e328 : q11EdgeS005G026082F02AtanP5 = N3.frac (7388554911042156541643159425659335253270448409745976489378198916594209395669401959296768145836620401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F02AtanP5_exact : (q11EdgeS005G026082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G026082F02AtanP5 = N3.frac (7388554911042156541643159425659335253270448409745976489378198916594209395669401959296768145836620401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a05fa624d627e328
  have hBridge2 : q11EdgeS005G026082F02AtanP4 = N3.frac (78496014047059880658578598283488787514673730091203949298760068806272188330851521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_135aacf618c66d69
  have hBridge3 : q11EdgeS005G026082F02AtanDown = N3.frac (9701881159) (549755813888) := by simp only [q11EdgeS005G026082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9701881159 : Int) * (9701881159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94126498023359183281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F02AtanDown ^ 2) = (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) := pow_two q11EdgeS005G026082F02AtanDown
  have hBridge10 : (q11EdgeS005G026082F02AtanDown ^ 2) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78496014047059880658578598283488787514673730091203949298760068806272188330851521 : Int) * (94126498023359183281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (7388554911042156541643159425659335253270448409745976489378198916594209395669401959296768145836620401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F02AtanP4 * (q11EdgeS005G026082F02AtanDown ^ 2)) = N3.frac (7388554911042156541643159425659335253270448409745976489378198916594209395669401959296768145836620401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7388554911042156541643159425659335253270448409745976489378198916594209395669401959296768145836620401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (7388554911042156541643159425659335253270448409745976489378198916594209395669401959296768145836620401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F02AtanP4 * (q11EdgeS005G026082F02AtanDown ^ 2)) = q11EdgeS005G026082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F02AtanDown ^ 2) 4 q11EdgeS005G026082F02AtanP4 q11EdgeS005G026082F02AtanP5 q11EdgeS005G026082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_25589861aa116a16 : q11EdgeS005G026082F02AtanP6 = N3.frac (695458799229690333981428147766740238322169462148826795599815313034109315711456941759677136336428067491045851028582715681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F02AtanP6_exact : (q11EdgeS005G026082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G026082F02AtanP6 = N3.frac (695458799229690333981428147766740238322169462148826795599815313034109315711456941759677136336428067491045851028582715681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_25589861aa116a16
  have hBridge2 : q11EdgeS005G026082F02AtanP5 = N3.frac (7388554911042156541643159425659335253270448409745976489378198916594209395669401959296768145836620401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a05fa624d627e328
  have hBridge3 : q11EdgeS005G026082F02AtanDown = N3.frac (9701881159) (549755813888) := by simp only [q11EdgeS005G026082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9701881159 : Int) * (9701881159 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (94126498023359183281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F02AtanDown ^ 2) = (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanDown) := pow_two q11EdgeS005G026082F02AtanDown
  have hBridge10 : (q11EdgeS005G026082F02AtanDown ^ 2) = N3.frac (94126498023359183281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7388554911042156541643159425659335253270448409745976489378198916594209395669401959296768145836620401 : Int) * (94126498023359183281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (695458799229690333981428147766740238322169462148826795599815313034109315711456941759677136336428067491045851028582715681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F02AtanP5 * (q11EdgeS005G026082F02AtanDown ^ 2)) = N3.frac (695458799229690333981428147766740238322169462148826795599815313034109315711456941759677136336428067491045851028582715681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (695458799229690333981428147766740238322169462148826795599815313034109315711456941759677136336428067491045851028582715681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (695458799229690333981428147766740238322169462148826795599815313034109315711456941759677136336428067491045851028582715681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F02AtanP5 * (q11EdgeS005G026082F02AtanDown ^ 2)) = q11EdgeS005G026082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F02AtanDown ^ 2) 5 q11EdgeS005G026082F02AtanP5 q11EdgeS005G026082F02AtanP6 q11EdgeS005G026082F02AtanP5_exact hBridge19
def q11EdgeS005G026082F02AtanSeries : QI := ⟨((333039260293423883276402899221280899983205678491487615496023803096359275147202391564185839788871985799469082742590573259305200346049585920365966811524936481 : Rat) / (45045 * 2 ^ 507)), ((333039260310589308502155696549524202748188689053725447766504335495301971127624244371138179144859516355539752734945325526473446401006753538739435222318271711 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G026082F02AtanShifted : QI := ⟨((472704390688078293943776259097692603712674519867260889162853387622441650946597956356267118580061288147081840955600850203534257960475191476286497120926043334324282381033297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((472704390689715316464175349539492704102334163785775067290738231876528070859093017933489968249699346168550785193063157425274679147943511286049230331394082232573176021786799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G026082F02AtanPositive : QI := ⟨((2354611646720013312682915547416732693472059490258649561357672696672375390345094195519708999975384559042225194543002894138474004379855816766575741833964187316192072968953681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2354611646721650335212314264319267761545724513198989862765074059539987802288978103512696641323431342974626566838864881094031667430515417301351304104558532826384764432294063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G026082F02AtanValue : QI := ⟨((1438350189177 : Rat) / 1099511627776), ((1438350189179 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_47593079e3f30528 : q11EdgeS005G026082F02AtanSeries.lo = N3.frac (333039260293423883276402899221280899983205678491487615496023803096359275147202391564185839788871985799469082742590573259305200346049585920365966811524936481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df40fba2708eedc4 : q11EdgeS005G026082F02AtanSeries.hi = N3.frac (333039260310589308502155696549524202748188689053725447766504335495301971127624244371138179144859516355539752734945325526473446401006753538739435222318271711) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F02AtanSeries_exact : atser q11EdgeS005G026082F02AtanRatio = q11EdgeS005G026082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G026082F02AtanRatio q11EdgeS005G026082F02AtanDown q11EdgeS005G026082F02AtanUp q11EdgeS005G026082F02AtanH0 q11EdgeS005G026082F02AtanP6 q11EdgeS005G026082F02AtanSeries
    q11EdgeS005G026082F02AtanDown_exact q11EdgeS005G026082F02AtanUp_exact q11EdgeS005G026082F02AtanH0_exact q11EdgeS005G026082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F02AtanDown = N3.frac (9701881159) (549755813888) := by simp only [q11EdgeS005G026082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082F02AtanUp = N3.frac (19403762319) (1099511627776) := by simp only [q11EdgeS005G026082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082F02AtanH0 = N3.frac (8736881969079789391292607156326139679625954462093140009188694318535169558169668213344519237752189686026653835225837737717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_62c6e0c29bc482a9
  have hBridge7 : q11EdgeS005G026082F02AtanP6 = N3.frac (695458799229690333981428147766740238322169462148826795599815313034109315711456941759677136336428067491045851028582715681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_25589861aa116a16
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (9701881159 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G026082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9701881159 : Int) * (8736881969079789391292607156326139679625954462093140009188694318535169558169668213344519237752189686026653835225837737717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (84764190564222029263069824025949142216965343763173414758296880284806706015276658564328383568661010625856118415792645657547745974003 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanH0) = N3.frac (84764190564222029263069824025949142216965343763173414758296880284806706015276658564328383568661010625856118415792645657547745974003) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9701881159 : Int) * (695458799229690333981428147766740238322169462148826795599815313034109315711456941759677136336428067491045851028582715681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6747258621107296364658835202730405045025025676826866342184192289405312294447366783697971914945465753350158143299327419738547754279 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanP6) = N3.frac (6747258621107296364658835202730405045025025676826866342184192289405312294447366783697971914945465753350158143299327419738547754279) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (6747258621107296364658835202730405045025025676826866342184192289405312294447366783697971914945465753350158143299327419738547754279 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6747258621107296364658835202730405045025025676826866342184192289405312294447366783697971914945465753350158143299327419738547754279 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanP6) / (13 : Rat)) = N3.frac (6747258621107296364658835202730405045025025676826866342184192289405312294447366783697971914945465753350158143299327419738547754279) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((84764190564222029263069824025949142216965343763173414758296880284806706015276658564328383568661010625856118415792645657547745974003 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6747258621107296364658835202730405045025025676826866342184192289405312294447366783697971914945465753350158143299327419738547754279 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (333039260293423883276402899221280899983205678491487615496023803096359275147202391564185839788871985799469082742590573259305200346049585920365966811524936481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanH0) - ((q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanP6) / (13 : Rat))) = N3.frac (333039260293423883276402899221280899983205678491487615496023803096359275147202391564185839788871985799469082742590573259305200346049585920365966811524936481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((84764190564222029263069824025949142216965343763173414758296880284806706015276658564328383568661010625856118415792645657547745974003 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6747258621107296364658835202730405045025025676826866342184192289405312294447366783697971914945465753350158143299327419738547754279 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (333039260293423883276449657723525173547012764219442537202985826524299685330953728016751418603072506051280109687961145336975916941982650259384754947462089951 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanH0) + ((q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanP6) / (13 : Rat))) = N3.frac (333039260293423883276449657723525173547012764219442537202985826524299685330953728016751418603072506051280109687961145336975916941982650259384754947462089951) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((19403762319 : Int) * 549755813888 - (9701881159 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G026082F02AtanUp - q11EdgeS005G026082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((333039260293423883276449657723525173547012764219442537202985826524299685330953728016751418603072506051280109687961145336975916941982650259384754947462089951 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (333039260310589308502155696549524202748188689053725447766504335495301971127624244371138179144859516355539752734945325526473446401006753538739435222318271711 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanH0) + ((q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G026082F02AtanUp - q11EdgeS005G026082F02AtanDown)) = N3.frac (333039260310589308502155696549524202748188689053725447766504335495301971127624244371138179144859516355539752734945325526473446401006753538739435222318271711) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G026082F02AtanSeries.lo = N3.frac (333039260293423883276402899221280899983205678491487615496023803096359275147202391564185839788871985799469082742590573259305200346049585920365966811524936481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_47593079e3f30528
  have hBridge52 : q11EdgeS005G026082F02AtanSeries.hi = N3.frac (333039260310589308502155696549524202748188689053725447766504335495301971127624244371138179144859516355539752734945325526473446401006753538739435222318271711) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df40fba2708eedc4
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (333039260293423883276402899221280899983205678491487615496023803096359275147202391564185839788871985799469082742590573259305200346049585920365966811524936481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (333039260293423883276402899221280899983205678491487615496023803096359275147202391564185839788871985799469082742590573259305200346049585920365966811524936481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanH0) - ((q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanP6) / (13 : Rat))) = q11EdgeS005G026082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (333039260310589308502155696549524202748188689053725447766504335495301971127624244371138179144859516355539752734945325526473446401006753538739435222318271711 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (333039260310589308502155696549524202748188689053725447766504335495301971127624244371138179144859516355539752734945325526473446401006753538739435222318271711 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanH0) + ((q11EdgeS005G026082F02AtanDown * q11EdgeS005G026082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G026082F02AtanUp - q11EdgeS005G026082F02AtanDown)) = q11EdgeS005G026082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_02d93ea0759ecda6 : q11EdgeS005G026082F02AtanShifted.lo = N3.frac (472704390688078293943776259097692603712674519867260889162853387622441650946597956356267118580061288147081840955600850203534257960475191476286497120926043334324282381033297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e299620ac64c19b : q11EdgeS005G026082F02AtanShifted.hi = N3.frac (472704390689715316464175349539492704102334163785775067290738231876528070859093017933489968249699346168550785193063157425274679147943511286049230331394082232573176021786799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F02AtanShifted_exact : atanS q11EdgeS005G026082F02AtanReduced = q11EdgeS005G026082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G026082F02AtanReduced q11EdgeS005G026082F02AtanRatio q11EdgeS005G026082F02AtanIndex q11EdgeS005G026082F02AtanSeries q11EdgeS005G026082F02AtanShifted
    q11EdgeS005G026082F02AtanIndex_exact q11EdgeS005G026082F02AtanRatio_exact q11EdgeS005G026082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082F02AtanSeries.lo = N3.frac (333039260293423883276402899221280899983205678491487615496023803096359275147202391564185839788871985799469082742590573259305200346049585920365966811524936481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_47593079e3f30528
  have hBridge9 : q11EdgeS005G026082F02AtanSeries.hi = N3.frac (333039260310589308502155696549524202748188689053725447766504335495301971127624244371138179144859516355539752734945325526473446401006753538739435222318271711) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df40fba2708eedc4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (333039260293423883276402899221280899983205678491487615496023803096359275147202391564185839788871985799469082742590573259305200346049585920365966811524936481 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (472704390688078293943776259097692603712674519867260889162853387622441650946597956356267118580061288147081840955600850203534257960475191476286497120926043334324282381033297 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G026082F02AtanSeries.lo) = N3.frac (472704390688078293943776259097692603712674519867260889162853387622441650946597956356267118580061288147081840955600850203534257960475191476286497120926043334324282381033297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (333039260310589308502155696549524202748188689053725447766504335495301971127624244371138179144859516355539752734945325526473446401006753538739435222318271711 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (472704390689715316464175349539492704102334163785775067290738231876528070859093017933489968249699346168550785193063157425274679147943511286049230331394082232573176021786799 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G026082F02AtanSeries.hi) = N3.frac (472704390689715316464175349539492704102334163785775067290738231876528070859093017933489968249699346168550785193063157425274679147943511286049230331394082232573176021786799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G026082F02AtanShifted.lo = N3.frac (472704390688078293943776259097692603712674519867260889162853387622441650946597956356267118580061288147081840955600850203534257960475191476286497120926043334324282381033297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02d93ea0759ecda6
  have hBridge21 : q11EdgeS005G026082F02AtanShifted.hi = N3.frac (472704390689715316464175349539492704102334163785775067290738231876528070859093017933489968249699346168550785193063157425274679147943511286049230331394082232573176021786799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e299620ac64c19b
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (472704390688078293943776259097692603712674519867260889162853387622441650946597956356267118580061288147081840955600850203534257960475191476286497120926043334324282381033297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (472704390688078293943776259097692603712674519867260889162853387622441650946597956356267118580061288147081840955600850203534257960475191476286497120926043334324282381033297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G026082F02AtanSeries.lo) = q11EdgeS005G026082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (472704390689715316464175349539492704102334163785775067290738231876528070859093017933489968249699346168550785193063157425274679147943511286049230331394082232573176021786799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (472704390689715316464175349539492704102334163785775067290738231876528070859093017933489968249699346168550785193063157425274679147943511286049230331394082232573176021786799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G026082F02AtanSeries.hi) = q11EdgeS005G026082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G026082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e955df973d30fe33 : q11EdgeS005G026082F02AtanPositive.lo = N3.frac (2354611646720013312682915547416732693472059490258649561357672696672375390345094195519708999975384559042225194543002894138474004379855816766575741833964187316192072968953681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_43881999aded387e : q11EdgeS005G026082F02AtanPositive.hi = N3.frac (2354611646721650335212314264319267761545724513198989862765074059539987802288978103512696641323431342974626566838864881094031667430515417301351304104558532826384764432294063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F02AtanPositive_exact : atanP q11EdgeS005G026082F02AtanMagnitude = q11EdgeS005G026082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082F02AtanMagnitude q11EdgeS005G026082F02AtanReduced q11EdgeS005G026082F02AtanShifted q11EdgeS005G026082F02AtanPositive
    q11EdgeS005G026082F02AtanReduced_exact q11EdgeS005G026082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F02AtanMagnitude = N3.frac (30951010330995850411589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8320674243725000000000 < (30951010330995850411589 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G026082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G026082F02AtanShifted.lo = N3.frac (472704390688078293943776259097692603712674519867260889162853387622441650946597956356267118580061288147081840955600850203534257960475191476286497120926043334324282381033297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02d93ea0759ecda6
  have hBridge24 : q11EdgeS005G026082F02AtanShifted.hi = N3.frac (472704390689715316464175349539492704102334163785775067290738231876528070859093017933489968249699346168550785193063157425274679147943511286049230331394082232573176021786799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e299620ac64c19b
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (472704390689715316464175349539492704102334163785775067290738231876528070859093017933489968249699346168550785193063157425274679147943511286049230331394082232573176021786799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2354611646720013312682915547416732693472059490258649561357672696672375390345094195519708999975384559042225194543002894138474004379855816766575741833964187316192072968953681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082F02AtanShifted.hi) = N3.frac (2354611646720013312682915547416732693472059490258649561357672696672375390345094195519708999975384559042225194543002894138474004379855816766575741833964187316192072968953681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (472704390688078293943776259097692603712674519867260889162853387622441650946597956356267118580061288147081840955600850203534257960475191476286497120926043334324282381033297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2354611646721650335212314264319267761545724513198989862765074059539987802288978103512696641323431342974626566838864881094031667430515417301351304104558532826384764432294063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082F02AtanShifted.lo) = N3.frac (2354611646721650335212314264319267761545724513198989862765074059539987802288978103512696641323431342974626566838864881094031667430515417301351304104558532826384764432294063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G026082F02AtanPositive.lo = N3.frac (2354611646720013312682915547416732693472059490258649561357672696672375390345094195519708999975384559042225194543002894138474004379855816766575741833964187316192072968953681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e955df973d30fe33
  have hBridge46 : q11EdgeS005G026082F02AtanPositive.hi = N3.frac (2354611646721650335212314264319267761545724513198989862765074059539987802288978103512696641323431342974626566838864881094031667430515417301351304104558532826384764432294063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_43881999aded387e
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2354611646720013312682915547416732693472059490258649561357672696672375390345094195519708999975384559042225194543002894138474004379855816766575741833964187316192072968953681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2354611646720013312682915547416732693472059490258649561357672696672375390345094195519708999975384559042225194543002894138474004379855816766575741833964187316192072968953681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082F02AtanShifted.hi) = q11EdgeS005G026082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2354611646721650335212314264319267761545724513198989862765074059539987802288978103512696641323431342974626566838864881094031667430515417301351304104558532826384764432294063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2354611646721650335212314264319267761545724513198989862765074059539987802288978103512696641323431342974626566838864881094031667430515417301351304104558532826384764432294063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082F02AtanShifted.lo) = q11EdgeS005G026082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G026082F02AtanValue_exact : atanI q11EdgeS005G026082F02AtanArgument = q11EdgeS005G026082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G026082F02AtanArgument q11EdgeS005G026082F02AtanMagnitude q11EdgeS005G026082F02AtanPositive q11EdgeS005G026082F02AtanValue
    q11EdgeS005G026082F02AtanMagnitude_exact q11EdgeS005G026082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F02AtanArgument = N3.frac (30951010330995850411589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8320674243725000000000 ≤ (30951010330995850411589 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G026082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082F02AtanPositive.lo = N3.frac (2354611646720013312682915547416732693472059490258649561357672696672375390345094195519708999975384559042225194543002894138474004379855816766575741833964187316192072968953681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e955df973d30fe33
  have hBridge10 : q11EdgeS005G026082F02AtanPositive.hi = N3.frac (2354611646721650335212314264319267761545724513198989862765074059539987802288978103512696641323431342974626566838864881094031667430515417301351304104558532826384764432294063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_43881999aded387e
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1438350189177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2354611646720013312682915547416732693472059490258649561357672696672375390345094195519708999975384559042225194543002894138474004379855816766575741833964187316192072968953681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1354542594758844659871549400319339937086116600974742432657662855820661228484538800147790641644435516026867813449282827428977956466181771520796815275766951962030907857043456 rfl
  have hInt13 : (2354611646720013312682915547416732693472059490258649561357672696672375390345094195519708999975384559042225194543002894138474004379855816766575741833964187316192072968953681 : Int) * 1099511627776 < ((1438350189177 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 445382697388148876929526404045884718817187121730455973620106427332297107197206382038694970035500430736580559188973317573587855559079550867962749241609048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS005G026082F02AtanPositive.lo) = N3.frac (1438350189177) 1099511627776 := root129_rdn_cert (1438350189177 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1438350189179 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2354611646721650335212314264319267761545724513198989862765074059539987802288978103512696641323431342974626566838864881094031667430515417301351304104558532826384764432294063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1354542608617019159102611034552513332472759414095880247109259819748962937744852350003107389680894770862822987357911353087679478913919016098876661651714342237953751030693887 rfl
  have hInt17 : (2354611646721650335212314264319267761545724513198989862765074059539987802288978103512696641323431342974626566838864881094031667430515417301351304104558532826384764432294063 : Int) * 1099511627776 ≤ (1438350189179 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 445382683529974377698464769812711323430544308609318159168509463403995397936892832183378221999041175900625385280344791914886333111342306289882902865661657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS005G026082F02AtanPositive.hi) = N3.frac (1438350189179) 1099511627776 := root129_rup_cert (1438350189179 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G026082F02AtanValue.lo = N3.frac (1438350189177) (1099511627776) := by simp only [q11EdgeS005G026082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G026082F02AtanValue.hi = N3.frac (1438350189179) (1099511627776) := by simp only [q11EdgeS005G026082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1438350189177 : Int) * 1099511627776 = (1438350189177 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G026082F02AtanPositive.lo) = q11EdgeS005G026082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1438350189179 : Int) * 1099511627776 = (1438350189179 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G026082F02AtanPositive.hi) = q11EdgeS005G026082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G026082F02 : EV := ⟨⟨((504023039675 : Rat) / 549755813888), ((1008046079355 : Rat) / 1099511627776)⟩, ⟨((2195065340993 : Rat) / 2199023255552), ((2195065340995 : Rat) / 2199023255552)⟩, ⟨((1438350189177 : Rat) / 1099511627776), ((1438350189179 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G026082F02AtU_exact : edge q11EdgeS005G026082F02U q11EdgeS005G026082Y = q11EdgeS005G026082F02 := by
  refine q11Edge082_exact q11EdgeS005G026082F02U q11EdgeS005G026082Y q11EdgeS005G026082F02LogArgument q11EdgeS005G026082F02AtanArgument q11EdgeS005G026082F02LogValue q11EdgeS005G026082F02AtanValue q11EdgeS005G026082F02
    q11EdgeS005G026082F02LogArgument_exact q11EdgeS005G026082F02AtanArgument_exact q11EdgeS005G026082F02LogValue_exact q11EdgeS005G026082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F02U = N3.frac (30951010330995850411589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (11811754332707400805000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 11811754332707400805000 ≤ (30951010330995850411589 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G026082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2362350866541480161 ≤ (1664134848745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G026082F02LogValue.lo = N3.frac (2195065340993) (1099511627776) := by simp only [q11EdgeS005G026082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G026082F02LogValue.hi = N3.frac (2195065340995) (1099511627776) := by simp only [q11EdgeS005G026082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2195065340993 : Int) * (2199023255552 : Int) = (2195065340993 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F02LogValue.lo) = N3.frac (2195065340993) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2195065340995 : Int) * (2199023255552 : Int) = (2195065340995 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F02LogValue.hi) = N3.frac (2195065340995) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G026082F02AtanValue.lo = N3.frac (1438350189177) (1099511627776) := by simp only [q11EdgeS005G026082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G026082F02AtanValue.hi = N3.frac (1438350189179) (1099511627776) := by simp only [q11EdgeS005G026082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2195065340993 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3957914559 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F02LogValue.lo) - (1 : Rat)) = N3.frac (-3957914559) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (30951010330995850411589 : Int) * (-3957914559 : Int) * (25974322466490669872455205519360000 : Int) = (-122501454404807885312614245424251 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F02LogValue.lo) - (1 : Rat))) = N3.frac (-122501454404807885312614245424251) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1664134848745000000 : Int) * (1438350189177 : Int) * (40584878853891671675711258624 : Int) = (37400135539193891109888515625 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G026082Y * q11EdgeS005G026082F02AtanValue.lo) = N3.frac (37400135539193891109888515625) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-122501454404807885312614245424251 : Int) * 40584878853891671675711258624 + (37400135539193891109888515625 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (23813585290679282425016035754575749 : Int) * 25974322466490669872455205519360000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F02AtanValue.lo)) = N3.frac (23813585290679282425016035754575749) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2195065340995 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3957914557 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F02LogValue.hi) - (1 : Rat)) = N3.frac (-3957914557) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (30951010330995850411589 : Int) * (-3957914557 : Int) * (25974322466490669872455205519360000 : Int) = (-122501454342905864650622544601073 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F02LogValue.hi) - (1 : Rat))) = N3.frac (-122501454342905864650622544601073) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1664134848745000000 : Int) * (1438350189179 : Int) * (40584878853891671675711258624 : Int) = (37400135539245895323911796875 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G026082Y * q11EdgeS005G026082F02AtanValue.hi) = N3.frac (37400135539245895323911796875) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-122501454342905864650622544601073 : Int) * 40584878853891671675711258624 + (37400135539245895323911796875 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (23813585290774467142652927455398927 : Int) * 25974322466490669872455205519360000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F02AtanValue.hi)) = N3.frac (23813585290774467142652927455398927) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt79 : (1008046079350 : Int) * 25974322466490669872455205519360000 ≤ (23813585290679282425016035754575749 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (23813585290679282425016035754575749 : Int) * 1099511627776 < ((1008046079350 : Int)+1) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F02AtanValue.lo))) = N3.frac (1008046079350) 1099511627776 := root129_rdn_cert (1008046079350 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt83 : ((1008046079355 : Int)-1) * 25974322466490669872455205519360000 < (23813585290774467142652927455398927 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (23813585290774467142652927455398927 : Int) * 1099511627776 ≤ (1008046079355 : Int) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F02AtanValue.hi))) = N3.frac (1008046079355) 1099511627776 := root129_rup_cert (1008046079355 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G026082F02.g.lo = N3.frac (504023039675) (549755813888) := by simp only [q11EdgeS005G026082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1008046079350 : Int) * 549755813888 = (504023039675 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F02AtanValue.lo))) = q11EdgeS005G026082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G026082F02.g.hi = N3.frac (1008046079355) (1099511627776) := by simp only [q11EdgeS005G026082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1008046079355 : Int) * 1099511627776 = (1008046079355 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F02AtanValue.hi))) = q11EdgeS005G026082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G026082F02.l.lo = N3.frac (2195065340993) (2199023255552) := by simp only [q11EdgeS005G026082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2195065340993 : Int) * 2199023255552 = (2195065340993 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F02LogValue.lo) = q11EdgeS005G026082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G026082F02.l.hi = N3.frac (2195065340995) (2199023255552) := by simp only [q11EdgeS005G026082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2195065340995 : Int) * 2199023255552 = (2195065340995 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F02LogValue.hi) = q11EdgeS005G026082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G026082F02.a.lo = N3.frac (1438350189177) (1099511627776) := by simp only [q11EdgeS005G026082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1438350189177 : Int) * 1099511627776 = (1438350189177 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G026082F02AtanValue.lo = q11EdgeS005G026082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G026082F02.a.hi = N3.frac (1438350189179) (1099511627776) := by simp only [q11EdgeS005G026082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1438350189179 : Int) * 1099511627776 = (1438350189179 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G026082F02AtanValue.hi = q11EdgeS005G026082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G026082F02_exact : edge (q11EdgeS005G026082X + frequencyEdge 2) q11EdgeS005G026082Y = q11EdgeS005G026082F02 := by
  rw [q11EdgeS005G026082F02U_exact]
  exact q11EdgeS005G026082F02AtU_exact

end Li2Lean.P0.Q11Data
end
