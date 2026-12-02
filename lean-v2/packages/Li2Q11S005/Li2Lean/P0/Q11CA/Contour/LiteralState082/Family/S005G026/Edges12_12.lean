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

def q11EdgeS005G026082F03U : Rat := ((42762764663703251216589 : Rat) / 11811754332707400805000)
def q11EdgeS005G026082F03LogArgument : Rat := ((1897887661553456036819297884462647908588794921 : Rat) / 139517540416232055270338490418914648025000000)
def q11EdgeS005G026082F03AtanArgument : Rat := ((42762764663703251216589 : Rat) / 8320674243725000000000)
theorem q11EdgeS005G026082F03U_exact : q11EdgeS005G026082X + frequencyEdge 3 = q11EdgeS005G026082F03U := by
  have hBridge1 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1421624499227348399089 : Int) * 2 + (7 : Int) * 11811754332707400805000) * (11811754332707400805000 : Int) = (42762764663703251216589 : Int) * 11811754332707400805000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082X + frequencyEdge 3) = N3.frac (42762764663703251216589) (11811754332707400805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G026082F03U = N3.frac (42762764663703251216589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (42762764663703251216589 : Int) * 11811754332707400805000 = (42762764663703251216589 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G026082X + frequencyEdge 3) = q11EdgeS005G026082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G026082F03LogArgument_exact : q11EdgeS005G026082F03U ^ 2 + q11EdgeS005G026082Y ^ 2 = q11EdgeS005G026082F03LogArgument := by
  have hBridge1 : q11EdgeS005G026082F03U = N3.frac (42762764663703251216589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (42762764663703251216589 : Int) * (42762764663703251216589 : Int) * (139517540416232055270338490418914648025000000 : Int) = (1828654041683267436117422259462647908588794921 : Int) * 11811754332707400805000 * 11811754332707400805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F03U * q11EdgeS005G026082F03U) = N3.frac (1828654041683267436117422259462647908588794921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F03U ^ 2) = (q11EdgeS005G026082F03U * q11EdgeS005G026082F03U) := pow_two q11EdgeS005G026082F03U
  have hBridge8 : (q11EdgeS005G026082F03U ^ 2) = N3.frac (1828654041683267436117422259462647908588794921) (139517540416232055270338490418914648025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1828654041683267436117422259462647908588794921 : Int) * 5580701616649282210813539616756585921 + (2769344794807544028075025000000000000 : Int) * 139517540416232055270338490418914648025000000) * (139517540416232055270338490418914648025000000 : Int) = (1897887661553456036819297884462647908588794921 : Int) * 139517540416232055270338490418914648025000000 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G026082F03U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = N3.frac (1897887661553456036819297884462647908588794921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082F03LogArgument = N3.frac (1897887661553456036819297884462647908588794921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1897887661553456036819297884462647908588794921 : Int) * 139517540416232055270338490418914648025000000 = (1897887661553456036819297884462647908588794921 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G026082F03U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = q11EdgeS005G026082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G026082F03AtanArgument_exact : q11EdgeS005G026082F03U / q11EdgeS005G026082Y = q11EdgeS005G026082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G026082F03U = N3.frac (42762764663703251216589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1664134848745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (42762764663703251216589 : Int) * 2362350866541480161 * (8320674243725000000000 : Int) = (42762764663703251216589 : Int) * 11811754332707400805000 * (1664134848745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F03U / q11EdgeS005G026082Y) = N3.frac (42762764663703251216589) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G026082F03AtanArgument = N3.frac (42762764663703251216589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (42762764663703251216589 : Int) * 8320674243725000000000 = (42762764663703251216589 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082F03U / q11EdgeS005G026082Y) = q11EdgeS005G026082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G026082F03LogK : Int := 4
def q11EdgeS005G026082F03LogDown : Rat := ((934806094033 : Rat) / 1099511627776)
def q11EdgeS005G026082F03LogUp : Rat := ((467403047017 : Rat) / 549755813888)
def q11EdgeS005G026082F03LogY : Rat := ((-164705533743 : Rat) / 2034317721809)
theorem q11EdgeS005G026082F03LogK_exact : logRed q11EdgeS005G026082F03LogArgument = q11EdgeS005G026082F03LogK := by
  have hBridge1 : q11EdgeS005G026082F03LogArgument = N3.frac (1897887661553456036819297884462647908588794921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139517540416232055270338490418914648025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-13255393599739890217948205963461388162716519 : Int) * 1897887661553456036819297884462647908588794921 + (180316022536862959335717092571886699581497438 : Int) * 139517540416232055270338490418914648025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G026082F03LogArgument.num = (1897887661553456036819297884462647908588794921 : Int) ∧ q11EdgeS005G026082F03LogArgument.den = (139517540416232055270338490418914648025000000 : Nat) := N3.canonical hInt2 (-13255393599739890217948205963461388162716519) (180316022536862959335717092571886699581497438) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1897887661553456036819297884462647908588794921 := by decide +kernel
  have hInt6 : (1897887661553456036819297884462647908588794921 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1897887661553456036819297884462647908588794921 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 139517540416232055270338490418914648025000000 := by decide +kernel
  have hInt9 : (139517540416232055270338490418914648025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 139517540416232055270338490418914648025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2232280646659712884325415846702634368400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1897887661553456036819297884462647908588794921 : Int) * 1 * (2232280646659712884325415846702634368400000000 : Int) = (1897887661553456036819297884462647908588794921 : Int) * 139517540416232055270338490418914648025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082F03LogArgument / pow2z (4 : Int)) = N3.frac (1897887661553456036819297884462647908588794921) (2232280646659712884325415846702634368400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2232280646659712884325415846702634368400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1897887661553456036819297884462647908588794921 : Int) * 3 ≤ (4 : Int) * 2232280646659712884325415846702634368400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G026082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2232280646659712884325415846702634368400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2232280646659712884325415846702634368400000000 ≤ (1897887661553456036819297884462647908588794921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G026082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 146 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G026082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G026082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1897887661553456036819297884462647908588794921 : Int) - (Nat.log2 139517540416232055270338490418914648025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G026082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G026082F03LogDown_exact : rdn (q11EdgeS005G026082F03LogArgument / pow2z q11EdgeS005G026082F03LogK) = q11EdgeS005G026082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G026082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G026082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F03LogArgument = N3.frac (1897887661553456036819297884462647908588794921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2232280646659712884325415846702634368400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1897887661553456036819297884462647908588794921 : Int) * 1 * (2232280646659712884325415846702634368400000000 : Int) = (1897887661553456036819297884462647908588794921 : Int) * 139517540416232055270338490418914648025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F03LogArgument / pow2z q11EdgeS005G026082F03LogK) = N3.frac (1897887661553456036819297884462647908588794921) (2232280646659712884325415846702634368400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2232280646659712884325415846702634368400000000 : Nat) := by decide +kernel
  have hInt17 : (934806094033 : Int) * 2232280646659712884325415846702634368400000000 ≤ (1897887661553456036819297884462647908588794921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1897887661553456036819297884462647908588794921 : Int) * 1099511627776 < ((934806094033 : Int)+1) * 2232280646659712884325415846702634368400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G026082F03LogArgument / pow2z q11EdgeS005G026082F03LogK)) = N3.frac (934806094033) 1099511627776 := root129_rdn_cert (934806094033 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082F03LogDown = N3.frac (934806094033) (1099511627776) := by simp only [q11EdgeS005G026082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (934806094033 : Int) * 1099511627776 = (934806094033 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G026082F03LogArgument / pow2z q11EdgeS005G026082F03LogK)) = q11EdgeS005G026082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082F03LogUp_exact : rup (q11EdgeS005G026082F03LogArgument / pow2z q11EdgeS005G026082F03LogK) = q11EdgeS005G026082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G026082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G026082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F03LogArgument = N3.frac (1897887661553456036819297884462647908588794921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2232280646659712884325415846702634368400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1897887661553456036819297884462647908588794921 : Int) * 1 * (2232280646659712884325415846702634368400000000 : Int) = (1897887661553456036819297884462647908588794921 : Int) * 139517540416232055270338490418914648025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F03LogArgument / pow2z q11EdgeS005G026082F03LogK) = N3.frac (1897887661553456036819297884462647908588794921) (2232280646659712884325415846702634368400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2232280646659712884325415846702634368400000000 : Nat) := by decide +kernel
  have hInt17 : ((934806094034 : Int)-1) * 2232280646659712884325415846702634368400000000 < (1897887661553456036819297884462647908588794921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1897887661553456036819297884462647908588794921 : Int) * 1099511627776 ≤ (934806094034 : Int) * 2232280646659712884325415846702634368400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G026082F03LogArgument / pow2z q11EdgeS005G026082F03LogK)) = N3.frac (934806094034) 1099511627776 := root129_rup_cert (934806094034 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082F03LogUp = N3.frac (467403047017) (549755813888) := by simp only [q11EdgeS005G026082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (934806094034 : Int) * 549755813888 = (467403047017 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G026082F03LogArgument / pow2z q11EdgeS005G026082F03LogK)) = q11EdgeS005G026082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082F03LogY_exact : logCoordinate q11EdgeS005G026082F03LogDown = q11EdgeS005G026082F03LogY := by
  have hBridge1 : q11EdgeS005G026082F03LogDown = N3.frac (934806094033) (1099511627776) := by simp only [q11EdgeS005G026082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((934806094033 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-164705533743 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082F03LogDown - (1 : Rat)) = N3.frac (-164705533743) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((934806094033 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2034317721809 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082F03LogDown + (1 : Rat)) = N3.frac (2034317721809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-164705533743 : Int) * 1099511627776 * (2034317721809 : Int) = (-164705533743 : Int) * 1099511627776 * (2034317721809 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G026082F03LogDown - (1 : Rat)) / (q11EdgeS005G026082F03LogDown + (1 : Rat))) = N3.frac (-164705533743) (2034317721809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G026082F03LogDown = ((q11EdgeS005G026082F03LogDown - (1 : Rat)) / (q11EdgeS005G026082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G026082F03LogDown = N3.frac (-164705533743) (2034317721809) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G026082F03LogY = N3.frac (-164705533743) (2034317721809) := by simp only [q11EdgeS005G026082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-164705533743 : Int) * 2034317721809 = (-164705533743 : Int) * 2034317721809 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G026082F03LogDown = q11EdgeS005G026082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G026082F03LogH0 : Rat := ((468382011208284918780558644440252548881481533491100632961449714976096871844596759389150804211326001453103468725892353130860172 : Rat) / 467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385)
def q11EdgeS005G026082F03LogH1 : Rat := ((113376683843554621159252195145181668245985075759263666158403925911602242332318401894190201176528077089 : Rat) / 338791295633874458415873552321123846700929842883569439283958470159045971602006848471024240867748170755)
def q11EdgeS005G026082F03LogH2 : Rat := ((5483306292143774693234505993135656222072348382523016331653296952591655950432 : Rat) / 27288107930520608097580670965402552663844527934696211359786786278902528146785)
def q11EdgeS005G026082F03LogH3 : Rat := ((189359986415989243667823384436326632204374111212535 : Rat) / 1318760270451212657853990161775488488433023286982797)
def q11EdgeS005G026082F03LogH4 : Rat := ((45767085741537857660867732 : Rat) / 409706410733349831509015619)
def q11EdgeS005G026082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082F03LogP1 : Rat := ((27127912845566511590049 : Rat) / 4138448593266159914232481)
def q11EdgeS005G026082F03LogP2 : Rat := ((735923655356652548106384217940469846235822401 : Rat) / 17126756759106657894207664438642707641987315415361)
def q11EdgeS005G026082F03LogP3 : Rat := ((19964072783505996996127930363590326574349516335843835130813682887649 : Rat) / 70878202416936644409300444065980656269726046583626523012433211114032540641)
def q11EdgeS005G026082F03LogP4 : Rat := ((541583626513497118662228245072910992120538194330745232676555754641721464359252696813404801 : Rat) / 293325797085605591702055023654652681126346184314778735310786554250256252469269998676211463954760321)
def q11EdgeS005G026082F03LogP5 : Rat := ((14692033418643994452628215832688149019562055526381385978688796425874546158590463667573987597469722114272000425249 : Rat) / 1213913732317599530526780997409775858394680798971129759765627777555322945636294709312516209894796981748935777279639028186401)
def q11EdgeS005G026082F03LogP6 : Rat := ((398564202105124886806610774875836354625469762239755597542051843457055575185535903731785516626195067918533935804048218460392815156747201 : Rat) / 5023719577856243581125300557683999807042650729474614322769551257953210591139348126294348614962560991004418141432592116932144776314676827041316690881)
theorem q11EdgeS005G026082F03LogH6_exact : hsum (q11EdgeS005G026082F03LogY ^ 2) 6 0 = q11EdgeS005G026082F03LogH6 := by
  have hBridge1 : q11EdgeS005G026082F03LogY = N3.frac (-164705533743) (2034317721809) := by simp only [q11EdgeS005G026082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164705533743 : Int) * (-164705533743 : Int) * (4138448593266159914232481 : Int) = (27127912845566511590049 : Int) * 2034317721809 * 2034317721809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) = N3.frac (27127912845566511590049) (4138448593266159914232481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F03LogY ^ 2) = (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) := pow_two q11EdgeS005G026082F03LogY
  have hBridge8 : (q11EdgeS005G026082F03LogY ^ 2) = N3.frac (27127912845566511590049) (4138448593266159914232481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G026082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G026082F03LogH5_exact : hsum (q11EdgeS005G026082F03LogY ^ 2) 5 1 = q11EdgeS005G026082F03LogH5 := by
  have hBridge1 : q11EdgeS005G026082F03LogY = N3.frac (-164705533743) (2034317721809) := by simp only [q11EdgeS005G026082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164705533743 : Int) * (-164705533743 : Int) * (4138448593266159914232481 : Int) = (27127912845566511590049 : Int) * 2034317721809 * 2034317721809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) = N3.frac (27127912845566511590049) (4138448593266159914232481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F03LogY ^ 2) = (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) := pow_two q11EdgeS005G026082F03LogY
  have hBridge8 : (q11EdgeS005G026082F03LogY ^ 2) = N3.frac (27127912845566511590049) (4138448593266159914232481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27127912845566511590049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4138448593266159914232481 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH6)) = q11EdgeS005G026082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F03LogY ^ 2) 5 0 q11EdgeS005G026082F03LogH6 q11EdgeS005G026082F03LogH5 q11EdgeS005G026082F03LogH6_exact hBridge32
theorem q11EdgeS005G026082F03LogH4_exact : hsum (q11EdgeS005G026082F03LogY ^ 2) 4 2 = q11EdgeS005G026082F03LogH4 := by
  have hBridge1 : q11EdgeS005G026082F03LogY = N3.frac (-164705533743) (2034317721809) := by simp only [q11EdgeS005G026082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164705533743 : Int) * (-164705533743 : Int) * (4138448593266159914232481 : Int) = (27127912845566511590049 : Int) * 2034317721809 * 2034317721809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) = N3.frac (27127912845566511590049) (4138448593266159914232481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F03LogY ^ 2) = (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) := pow_two q11EdgeS005G026082F03LogY
  have hBridge8 : (q11EdgeS005G026082F03LogY ^ 2) = N3.frac (27127912845566511590049) (4138448593266159914232481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F03LogH4 = N3.frac (45767085741537857660867732) (409706410733349831509015619) := by simp only [q11EdgeS005G026082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45522934525927759056557291 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27127912845566511590049 : Int) * (1 : Int) * (45522934525927759056557291 : Int) = (27127912845566511590049 : Int) * 4138448593266159914232481 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH5) = N3.frac (27127912845566511590049) (45522934525927759056557291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45522934525927759056557291 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (409706410733349831509015619 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45522934525927759056557291 + (27127912845566511590049 : Int) * 9) * (409706410733349831509015619 : Int) = (45767085741537857660867732 : Int) * 9 * 45522934525927759056557291 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH5)) = N3.frac (45767085741537857660867732) (409706410733349831509015619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (409706410733349831509015619 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (409706410733349831509015619 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45767085741537857660867732 : Int) * 409706410733349831509015619 = (45767085741537857660867732 : Int) * 409706410733349831509015619 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH5)) = q11EdgeS005G026082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F03LogY ^ 2) 4 1 q11EdgeS005G026082F03LogH5 q11EdgeS005G026082F03LogH4 q11EdgeS005G026082F03LogH5_exact hBridge32
theorem q11EdgeS005G026082F03LogH3_exact : hsum (q11EdgeS005G026082F03LogY ^ 2) 3 3 = q11EdgeS005G026082F03LogH3 := by
  have hBridge1 : q11EdgeS005G026082F03LogY = N3.frac (-164705533743) (2034317721809) := by simp only [q11EdgeS005G026082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164705533743 : Int) * (-164705533743 : Int) * (4138448593266159914232481 : Int) = (27127912845566511590049 : Int) * 2034317721809 * 2034317721809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) = N3.frac (27127912845566511590049) (4138448593266159914232481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F03LogY ^ 2) = (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) := pow_two q11EdgeS005G026082F03LogY
  have hBridge8 : (q11EdgeS005G026082F03LogY ^ 2) = N3.frac (27127912845566511590049) (4138448593266159914232481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F03LogH3 = N3.frac (189359986415989243667823384436326632204374111212535) (1318760270451212657853990161775488488433023286982797) := by simp only [q11EdgeS005G026082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F03LogH4 = N3.frac (45767085741537857660867732) (409706410733349831509015619) := by simp only [q11EdgeS005G026082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (409706410733349831509015619 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (188394324350173236836284308825069784061860469568971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27127912845566511590049 : Int) * (45767085741537857660867732 : Int) * (188394324350173236836284308825069784061860469568971 : Int) = (137951723688000975934153658750978306073377377652 : Int) * 4138448593266159914232481 * 409706410733349831509015619 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH4) = N3.frac (137951723688000975934153658750978306073377377652) (188394324350173236836284308825069784061860469568971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (188394324350173236836284308825069784061860469568971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1318760270451212657853990161775488488433023286982797 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 188394324350173236836284308825069784061860469568971 + (137951723688000975934153658750978306073377377652 : Int) * 7) * (1318760270451212657853990161775488488433023286982797 : Int) = (189359986415989243667823384436326632204374111212535 : Int) * 7 * 188394324350173236836284308825069784061860469568971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH4)) = N3.frac (189359986415989243667823384436326632204374111212535) (1318760270451212657853990161775488488433023286982797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1318760270451212657853990161775488488433023286982797 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1318760270451212657853990161775488488433023286982797 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (189359986415989243667823384436326632204374111212535 : Int) * 1318760270451212657853990161775488488433023286982797 = (189359986415989243667823384436326632204374111212535 : Int) * 1318760270451212657853990161775488488433023286982797 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH4)) = q11EdgeS005G026082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F03LogY ^ 2) 3 2 q11EdgeS005G026082F03LogH4 q11EdgeS005G026082F03LogH3 q11EdgeS005G026082F03LogH4_exact hBridge32
theorem q11EdgeS005G026082F03LogH2_exact : hsum (q11EdgeS005G026082F03LogY ^ 2) 2 4 = q11EdgeS005G026082F03LogH2 := by
  have hBridge1 : q11EdgeS005G026082F03LogY = N3.frac (-164705533743) (2034317721809) := by simp only [q11EdgeS005G026082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164705533743 : Int) * (-164705533743 : Int) * (4138448593266159914232481 : Int) = (27127912845566511590049 : Int) * 2034317721809 * 2034317721809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) = N3.frac (27127912845566511590049) (4138448593266159914232481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F03LogY ^ 2) = (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) := pow_two q11EdgeS005G026082F03LogY
  have hBridge8 : (q11EdgeS005G026082F03LogY ^ 2) = N3.frac (27127912845566511590049) (4138448593266159914232481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F03LogH2 = N3.frac (5483306292143774693234505993135656222072348382523016331653296952591655950432) (27288107930520608097580670965402552663844527934696211359786786278902528146785) := by simp only [q11EdgeS005G026082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F03LogH3 = N3.frac (189359986415989243667823384436326632204374111212535) (1318760270451212657853990161775488488433023286982797) := by simp only [q11EdgeS005G026082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1318760270451212657853990161775488488433023286982797 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5457621586104121619516134193080510532768905586939242271957357255780505629357 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27127912845566511590049 : Int) * (189359986415989243667823384436326632204374111212535 : Int) * (5457621586104121619516134193080510532768905586939242271957357255780505629357 : Int) = (5136941207930614743674360011029137860688559116754811939187939362230064215 : Int) * 4138448593266159914232481 * 1318760270451212657853990161775488488433023286982797 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH3) = N3.frac (5136941207930614743674360011029137860688559116754811939187939362230064215) (5457621586104121619516134193080510532768905586939242271957357255780505629357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5457621586104121619516134193080510532768905586939242271957357255780505629357 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27288107930520608097580670965402552663844527934696211359786786278902528146785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5457621586104121619516134193080510532768905586939242271957357255780505629357 + (5136941207930614743674360011029137860688559116754811939187939362230064215 : Int) * 5) * (27288107930520608097580670965402552663844527934696211359786786278902528146785 : Int) = (5483306292143774693234505993135656222072348382523016331653296952591655950432 : Int) * 5 * 5457621586104121619516134193080510532768905586939242271957357255780505629357 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH3)) = N3.frac (5483306292143774693234505993135656222072348382523016331653296952591655950432) (27288107930520608097580670965402552663844527934696211359786786278902528146785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27288107930520608097580670965402552663844527934696211359786786278902528146785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27288107930520608097580670965402552663844527934696211359786786278902528146785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5483306292143774693234505993135656222072348382523016331653296952591655950432 : Int) * 27288107930520608097580670965402552663844527934696211359786786278902528146785 = (5483306292143774693234505993135656222072348382523016331653296952591655950432 : Int) * 27288107930520608097580670965402552663844527934696211359786786278902528146785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH3)) = q11EdgeS005G026082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F03LogY ^ 2) 2 3 q11EdgeS005G026082F03LogH3 q11EdgeS005G026082F03LogH2 q11EdgeS005G026082F03LogH3_exact hBridge32
theorem q11EdgeS005G026082F03LogH1_exact : hsum (q11EdgeS005G026082F03LogY ^ 2) 1 5 = q11EdgeS005G026082F03LogH1 := by
  have hBridge1 : q11EdgeS005G026082F03LogY = N3.frac (-164705533743) (2034317721809) := by simp only [q11EdgeS005G026082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164705533743 : Int) * (-164705533743 : Int) * (4138448593266159914232481 : Int) = (27127912845566511590049 : Int) * 2034317721809 * 2034317721809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) = N3.frac (27127912845566511590049) (4138448593266159914232481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F03LogY ^ 2) = (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) := pow_two q11EdgeS005G026082F03LogY
  have hBridge8 : (q11EdgeS005G026082F03LogY ^ 2) = N3.frac (27127912845566511590049) (4138448593266159914232481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F03LogH1 = N3.frac (113376683843554621159252195145181668245985075759263666158403925911602242332318401894190201176528077089) (338791295633874458415873552321123846700929842883569439283958470159045971602006848471024240867748170755) := by simp only [q11EdgeS005G026082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F03LogH2 = N3.frac (5483306292143774693234505993135656222072348382523016331653296952591655950432) (27288107930520608097580670965402552663844527934696211359786786278902528146785) := by simp only [q11EdgeS005G026082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27288107930520608097580670965402552663844527934696211359786786278902528146785 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (112930431877958152805291184107041282233643280961189813094652823386348657200668949490341413622582723585 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27127912845566511590049 : Int) * (5483306292143774693234505993135656222072348382523016331653296952591655950432 : Int) * (112930431877958152805291184107041282233643280961189813094652823386348657200668949490341413622582723585 : Int) = (148750655198822784653670346046795337447264932691284354583700841751195043883150801282929184648451168 : Int) * 4138448593266159914232481 * 27288107930520608097580670965402552663844527934696211359786786278902528146785 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH2) = N3.frac (148750655198822784653670346046795337447264932691284354583700841751195043883150801282929184648451168) (112930431877958152805291184107041282233643280961189813094652823386348657200668949490341413622582723585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (112930431877958152805291184107041282233643280961189813094652823386348657200668949490341413622582723585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (338791295633874458415873552321123846700929842883569439283958470159045971602006848471024240867748170755 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 112930431877958152805291184107041282233643280961189813094652823386348657200668949490341413622582723585 + (148750655198822784653670346046795337447264932691284354583700841751195043883150801282929184648451168 : Int) * 3) * (338791295633874458415873552321123846700929842883569439283958470159045971602006848471024240867748170755 : Int) = (113376683843554621159252195145181668245985075759263666158403925911602242332318401894190201176528077089 : Int) * 3 * 112930431877958152805291184107041282233643280961189813094652823386348657200668949490341413622582723585 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH2)) = N3.frac (113376683843554621159252195145181668245985075759263666158403925911602242332318401894190201176528077089) (338791295633874458415873552321123846700929842883569439283958470159045971602006848471024240867748170755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (338791295633874458415873552321123846700929842883569439283958470159045971602006848471024240867748170755 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (338791295633874458415873552321123846700929842883569439283958470159045971602006848471024240867748170755 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (113376683843554621159252195145181668245985075759263666158403925911602242332318401894190201176528077089 : Int) * 338791295633874458415873552321123846700929842883569439283958470159045971602006848471024240867748170755 = (113376683843554621159252195145181668245985075759263666158403925911602242332318401894190201176528077089 : Int) * 338791295633874458415873552321123846700929842883569439283958470159045971602006848471024240867748170755 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH2)) = q11EdgeS005G026082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F03LogY ^ 2) 1 4 q11EdgeS005G026082F03LogH2 q11EdgeS005G026082F03LogH1 q11EdgeS005G026082F03LogH2_exact hBridge32
theorem q11EdgeS005G026082F03LogH0_exact : hsum (q11EdgeS005G026082F03LogY ^ 2) 0 6 = q11EdgeS005G026082F03LogH0 := by
  have hBridge1 : q11EdgeS005G026082F03LogY = N3.frac (-164705533743) (2034317721809) := by simp only [q11EdgeS005G026082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-164705533743 : Int) * (-164705533743 : Int) * (4138448593266159914232481 : Int) = (27127912845566511590049 : Int) * 2034317721809 * 2034317721809 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) = N3.frac (27127912845566511590049) (4138448593266159914232481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F03LogY ^ 2) = (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) := pow_two q11EdgeS005G026082F03LogY
  have hBridge8 : (q11EdgeS005G026082F03LogY ^ 2) = N3.frac (27127912845566511590049) (4138448593266159914232481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F03LogH0 = N3.frac (468382011208284918780558644440252548881481533491100632961449714976096871844596759389150804211326001453103468725892353130860172) (467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385) := by simp only [q11EdgeS005G026082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F03LogH1 = N3.frac (113376683843554621159252195145181668245985075759263666158403925911602242332318401894190201176528077089) (338791295633874458415873552321123846700929842883569439283958470159045971602006848471024240867748170755) := by simp only [q11EdgeS005G026082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (338791295633874458415873552321123846700929842883569439283958470159045971602006848471024240867748170755 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (27127912845566511590049 : Int) * (113376683843554621159252195145181668245985075759263666158403925911602242332318401894190201176528077089 : Int) * (467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385 : Int) = (1025224266009099527747960437488843399529425887215675451683020617297537774623296303832063401829163479763194473231327279095787 : Int) * 4138448593266159914232481 * 338791295633874458415873552321123846700929842883569439283958470159045971602006848471024240867748170755 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH1) = N3.frac (1025224266009099527747960437488843399529425887215675451683020617297537774623296303832063401829163479763194473231327279095787) (467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385 + (1025224266009099527747960437488843399529425887215675451683020617297537774623296303832063401829163479763194473231327279095787 : Int) * 1) * (467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385 : Int) = (468382011208284918780558644440252548881481533491100632961449714976096871844596759389150804211326001453103468725892353130860172 : Int) * 1 * 467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH1)) = N3.frac (468382011208284918780558644440252548881481533491100632961449714976096871844596759389150804211326001453103468725892353130860172) (467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (468382011208284918780558644440252548881481533491100632961449714976096871844596759389150804211326001453103468725892353130860172 : Int) * 467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385 = (468382011208284918780558644440252548881481533491100632961449714976096871844596759389150804211326001453103468725892353130860172 : Int) * 467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082F03LogY ^ 2) * q11EdgeS005G026082F03LogH1)) = q11EdgeS005G026082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F03LogY ^ 2) 0 5 q11EdgeS005G026082F03LogH1 q11EdgeS005G026082F03LogH0 q11EdgeS005G026082F03LogH1_exact hBridge32
theorem q11EdgeS005G026082F03LogP0_exact : (q11EdgeS005G026082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G026082F03LogP0 := by
  have hBridge1 : q11EdgeS005G026082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G026082F03LogP1_exact : (q11EdgeS005G026082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G026082F03LogP1 := by
  have hBridge1 : q11EdgeS005G026082F03LogP1 = N3.frac (27127912845566511590049) (4138448593266159914232481) := by simp only [q11EdgeS005G026082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F03LogY = N3.frac (-164705533743) (2034317721809) := by simp only [q11EdgeS005G026082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164705533743 : Int) * (-164705533743 : Int) * (4138448593266159914232481 : Int) = (27127912845566511590049 : Int) * 2034317721809 * 2034317721809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) = N3.frac (27127912845566511590049) (4138448593266159914232481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F03LogY ^ 2) = (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) := pow_two q11EdgeS005G026082F03LogY
  have hBridge10 : (q11EdgeS005G026082F03LogY ^ 2) = N3.frac (27127912845566511590049) (4138448593266159914232481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (27127912845566511590049 : Int) * (4138448593266159914232481 : Int) = (27127912845566511590049 : Int) * 1 * 4138448593266159914232481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F03LogP0 * (q11EdgeS005G026082F03LogY ^ 2)) = N3.frac (27127912845566511590049) (4138448593266159914232481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27127912845566511590049 : Int) * 4138448593266159914232481 = (27127912845566511590049 : Int) * 4138448593266159914232481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F03LogP0 * (q11EdgeS005G026082F03LogY ^ 2)) = q11EdgeS005G026082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F03LogY ^ 2) 0 q11EdgeS005G026082F03LogP0 q11EdgeS005G026082F03LogP1 q11EdgeS005G026082F03LogP0_exact hBridge19
theorem q11EdgeS005G026082F03LogP2_exact : (q11EdgeS005G026082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G026082F03LogP2 := by
  have hBridge1 : q11EdgeS005G026082F03LogP2 = N3.frac (735923655356652548106384217940469846235822401) (17126756759106657894207664438642707641987315415361) := by simp only [q11EdgeS005G026082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F03LogP1 = N3.frac (27127912845566511590049) (4138448593266159914232481) := by simp only [q11EdgeS005G026082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F03LogY = N3.frac (-164705533743) (2034317721809) := by simp only [q11EdgeS005G026082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164705533743 : Int) * (-164705533743 : Int) * (4138448593266159914232481 : Int) = (27127912845566511590049 : Int) * 2034317721809 * 2034317721809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) = N3.frac (27127912845566511590049) (4138448593266159914232481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F03LogY ^ 2) = (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) := pow_two q11EdgeS005G026082F03LogY
  have hBridge10 : (q11EdgeS005G026082F03LogY ^ 2) = N3.frac (27127912845566511590049) (4138448593266159914232481) := hBridge9.trans hBridge8
  have hInt11 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17126756759106657894207664438642707641987315415361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27127912845566511590049 : Int) * (27127912845566511590049 : Int) * (17126756759106657894207664438642707641987315415361 : Int) = (735923655356652548106384217940469846235822401 : Int) * 4138448593266159914232481 * 4138448593266159914232481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F03LogP1 * (q11EdgeS005G026082F03LogY ^ 2)) = N3.frac (735923655356652548106384217940469846235822401) (17126756759106657894207664438642707641987315415361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17126756759106657894207664438642707641987315415361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17126756759106657894207664438642707641987315415361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (735923655356652548106384217940469846235822401 : Int) * 17126756759106657894207664438642707641987315415361 = (735923655356652548106384217940469846235822401 : Int) * 17126756759106657894207664438642707641987315415361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F03LogP1 * (q11EdgeS005G026082F03LogY ^ 2)) = q11EdgeS005G026082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F03LogY ^ 2) 1 q11EdgeS005G026082F03LogP1 q11EdgeS005G026082F03LogP2 q11EdgeS005G026082F03LogP1_exact hBridge19
theorem q11EdgeS005G026082F03LogP3_exact : (q11EdgeS005G026082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G026082F03LogP3 := by
  have hBridge1 : q11EdgeS005G026082F03LogP3 = N3.frac (19964072783505996996127930363590326574349516335843835130813682887649) (70878202416936644409300444065980656269726046583626523012433211114032540641) := by simp only [q11EdgeS005G026082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F03LogP2 = N3.frac (735923655356652548106384217940469846235822401) (17126756759106657894207664438642707641987315415361) := by simp only [q11EdgeS005G026082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F03LogY = N3.frac (-164705533743) (2034317721809) := by simp only [q11EdgeS005G026082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164705533743 : Int) * (-164705533743 : Int) * (4138448593266159914232481 : Int) = (27127912845566511590049 : Int) * 2034317721809 * 2034317721809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) = N3.frac (27127912845566511590049) (4138448593266159914232481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F03LogY ^ 2) = (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) := pow_two q11EdgeS005G026082F03LogY
  have hBridge10 : (q11EdgeS005G026082F03LogY ^ 2) = N3.frac (27127912845566511590049) (4138448593266159914232481) := hBridge9.trans hBridge8
  have hInt11 : (17126756759106657894207664438642707641987315415361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (70878202416936644409300444065980656269726046583626523012433211114032540641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (735923655356652548106384217940469846235822401 : Int) * (27127912845566511590049 : Int) * (70878202416936644409300444065980656269726046583626523012433211114032540641 : Int) = (19964072783505996996127930363590326574349516335843835130813682887649 : Int) * 17126756759106657894207664438642707641987315415361 * 4138448593266159914232481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F03LogP2 * (q11EdgeS005G026082F03LogY ^ 2)) = N3.frac (19964072783505996996127930363590326574349516335843835130813682887649) (70878202416936644409300444065980656269726046583626523012433211114032540641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70878202416936644409300444065980656269726046583626523012433211114032540641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (70878202416936644409300444065980656269726046583626523012433211114032540641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19964072783505996996127930363590326574349516335843835130813682887649 : Int) * 70878202416936644409300444065980656269726046583626523012433211114032540641 = (19964072783505996996127930363590326574349516335843835130813682887649 : Int) * 70878202416936644409300444065980656269726046583626523012433211114032540641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F03LogP2 * (q11EdgeS005G026082F03LogY ^ 2)) = q11EdgeS005G026082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F03LogY ^ 2) 2 q11EdgeS005G026082F03LogP2 q11EdgeS005G026082F03LogP3 q11EdgeS005G026082F03LogP2_exact hBridge19
theorem q11EdgeS005G026082F03LogP4_exact : (q11EdgeS005G026082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G026082F03LogP4 := by
  have hBridge1 : q11EdgeS005G026082F03LogP4 = N3.frac (541583626513497118662228245072910992120538194330745232676555754641721464359252696813404801) (293325797085605591702055023654652681126346184314778735310786554250256252469269998676211463954760321) := by simp only [q11EdgeS005G026082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F03LogP3 = N3.frac (19964072783505996996127930363590326574349516335843835130813682887649) (70878202416936644409300444065980656269726046583626523012433211114032540641) := by simp only [q11EdgeS005G026082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F03LogY = N3.frac (-164705533743) (2034317721809) := by simp only [q11EdgeS005G026082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164705533743 : Int) * (-164705533743 : Int) * (4138448593266159914232481 : Int) = (27127912845566511590049 : Int) * 2034317721809 * 2034317721809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) = N3.frac (27127912845566511590049) (4138448593266159914232481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F03LogY ^ 2) = (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) := pow_two q11EdgeS005G026082F03LogY
  have hBridge10 : (q11EdgeS005G026082F03LogY ^ 2) = N3.frac (27127912845566511590049) (4138448593266159914232481) := hBridge9.trans hBridge8
  have hInt11 : (70878202416936644409300444065980656269726046583626523012433211114032540641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (293325797085605591702055023654652681126346184314778735310786554250256252469269998676211463954760321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19964072783505996996127930363590326574349516335843835130813682887649 : Int) * (27127912845566511590049 : Int) * (293325797085605591702055023654652681126346184314778735310786554250256252469269998676211463954760321 : Int) = (541583626513497118662228245072910992120538194330745232676555754641721464359252696813404801 : Int) * 70878202416936644409300444065980656269726046583626523012433211114032540641 * 4138448593266159914232481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F03LogP3 * (q11EdgeS005G026082F03LogY ^ 2)) = N3.frac (541583626513497118662228245072910992120538194330745232676555754641721464359252696813404801) (293325797085605591702055023654652681126346184314778735310786554250256252469269998676211463954760321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (293325797085605591702055023654652681126346184314778735310786554250256252469269998676211463954760321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (293325797085605591702055023654652681126346184314778735310786554250256252469269998676211463954760321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (541583626513497118662228245072910992120538194330745232676555754641721464359252696813404801 : Int) * 293325797085605591702055023654652681126346184314778735310786554250256252469269998676211463954760321 = (541583626513497118662228245072910992120538194330745232676555754641721464359252696813404801 : Int) * 293325797085605591702055023654652681126346184314778735310786554250256252469269998676211463954760321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F03LogP3 * (q11EdgeS005G026082F03LogY ^ 2)) = q11EdgeS005G026082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F03LogY ^ 2) 3 q11EdgeS005G026082F03LogP3 q11EdgeS005G026082F03LogP4 q11EdgeS005G026082F03LogP3_exact hBridge19
theorem q11EdgeS005G026082F03LogP5_exact : (q11EdgeS005G026082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G026082F03LogP5 := by
  have hBridge1 : q11EdgeS005G026082F03LogP5 = N3.frac (14692033418643994452628215832688149019562055526381385978688796425874546158590463667573987597469722114272000425249) (1213913732317599530526780997409775858394680798971129759765627777555322945636294709312516209894796981748935777279639028186401) := by simp only [q11EdgeS005G026082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F03LogP4 = N3.frac (541583626513497118662228245072910992120538194330745232676555754641721464359252696813404801) (293325797085605591702055023654652681126346184314778735310786554250256252469269998676211463954760321) := by simp only [q11EdgeS005G026082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F03LogY = N3.frac (-164705533743) (2034317721809) := by simp only [q11EdgeS005G026082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164705533743 : Int) * (-164705533743 : Int) * (4138448593266159914232481 : Int) = (27127912845566511590049 : Int) * 2034317721809 * 2034317721809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) = N3.frac (27127912845566511590049) (4138448593266159914232481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F03LogY ^ 2) = (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) := pow_two q11EdgeS005G026082F03LogY
  have hBridge10 : (q11EdgeS005G026082F03LogY ^ 2) = N3.frac (27127912845566511590049) (4138448593266159914232481) := hBridge9.trans hBridge8
  have hInt11 : (293325797085605591702055023654652681126346184314778735310786554250256252469269998676211463954760321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1213913732317599530526780997409775858394680798971129759765627777555322945636294709312516209894796981748935777279639028186401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (541583626513497118662228245072910992120538194330745232676555754641721464359252696813404801 : Int) * (27127912845566511590049 : Int) * (1213913732317599530526780997409775858394680798971129759765627777555322945636294709312516209894796981748935777279639028186401 : Int) = (14692033418643994452628215832688149019562055526381385978688796425874546158590463667573987597469722114272000425249 : Int) * 293325797085605591702055023654652681126346184314778735310786554250256252469269998676211463954760321 * 4138448593266159914232481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F03LogP4 * (q11EdgeS005G026082F03LogY ^ 2)) = N3.frac (14692033418643994452628215832688149019562055526381385978688796425874546158590463667573987597469722114272000425249) (1213913732317599530526780997409775858394680798971129759765627777555322945636294709312516209894796981748935777279639028186401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1213913732317599530526780997409775858394680798971129759765627777555322945636294709312516209894796981748935777279639028186401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1213913732317599530526780997409775858394680798971129759765627777555322945636294709312516209894796981748935777279639028186401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14692033418643994452628215832688149019562055526381385978688796425874546158590463667573987597469722114272000425249 : Int) * 1213913732317599530526780997409775858394680798971129759765627777555322945636294709312516209894796981748935777279639028186401 = (14692033418643994452628215832688149019562055526381385978688796425874546158590463667573987597469722114272000425249 : Int) * 1213913732317599530526780997409775858394680798971129759765627777555322945636294709312516209894796981748935777279639028186401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F03LogP4 * (q11EdgeS005G026082F03LogY ^ 2)) = q11EdgeS005G026082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F03LogY ^ 2) 4 q11EdgeS005G026082F03LogP4 q11EdgeS005G026082F03LogP5 q11EdgeS005G026082F03LogP4_exact hBridge19
theorem q11EdgeS005G026082F03LogP6_exact : (q11EdgeS005G026082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G026082F03LogP6 := by
  have hBridge1 : q11EdgeS005G026082F03LogP6 = N3.frac (398564202105124886806610774875836354625469762239755597542051843457055575185535903731785516626195067918533935804048218460392815156747201) (5023719577856243581125300557683999807042650729474614322769551257953210591139348126294348614962560991004418141432592116932144776314676827041316690881) := by simp only [q11EdgeS005G026082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F03LogP5 = N3.frac (14692033418643994452628215832688149019562055526381385978688796425874546158590463667573987597469722114272000425249) (1213913732317599530526780997409775858394680798971129759765627777555322945636294709312516209894796981748935777279639028186401) := by simp only [q11EdgeS005G026082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F03LogY = N3.frac (-164705533743) (2034317721809) := by simp only [q11EdgeS005G026082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-164705533743 : Int) * (-164705533743 : Int) * (4138448593266159914232481 : Int) = (27127912845566511590049 : Int) * 2034317721809 * 2034317721809 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) = N3.frac (27127912845566511590049) (4138448593266159914232481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F03LogY ^ 2) = (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) := pow_two q11EdgeS005G026082F03LogY
  have hBridge10 : (q11EdgeS005G026082F03LogY ^ 2) = N3.frac (27127912845566511590049) (4138448593266159914232481) := hBridge9.trans hBridge8
  have hInt11 : (1213913732317599530526780997409775858394680798971129759765627777555322945636294709312516209894796981748935777279639028186401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5023719577856243581125300557683999807042650729474614322769551257953210591139348126294348614962560991004418141432592116932144776314676827041316690881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14692033418643994452628215832688149019562055526381385978688796425874546158590463667573987597469722114272000425249 : Int) * (27127912845566511590049 : Int) * (5023719577856243581125300557683999807042650729474614322769551257953210591139348126294348614962560991004418141432592116932144776314676827041316690881 : Int) = (398564202105124886806610774875836354625469762239755597542051843457055575185535903731785516626195067918533935804048218460392815156747201 : Int) * 1213913732317599530526780997409775858394680798971129759765627777555322945636294709312516209894796981748935777279639028186401 * 4138448593266159914232481 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F03LogP5 * (q11EdgeS005G026082F03LogY ^ 2)) = N3.frac (398564202105124886806610774875836354625469762239755597542051843457055575185535903731785516626195067918533935804048218460392815156747201) (5023719577856243581125300557683999807042650729474614322769551257953210591139348126294348614962560991004418141432592116932144776314676827041316690881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5023719577856243581125300557683999807042650729474614322769551257953210591139348126294348614962560991004418141432592116932144776314676827041316690881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5023719577856243581125300557683999807042650729474614322769551257953210591139348126294348614962560991004418141432592116932144776314676827041316690881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (398564202105124886806610774875836354625469762239755597542051843457055575185535903731785516626195067918533935804048218460392815156747201 : Int) * 5023719577856243581125300557683999807042650729474614322769551257953210591139348126294348614962560991004418141432592116932144776314676827041316690881 = (398564202105124886806610774875836354625469762239755597542051843457055575185535903731785516626195067918533935804048218460392815156747201 : Int) * 5023719577856243581125300557683999807042650729474614322769551257953210591139348126294348614962560991004418141432592116932144776314676827041316690881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F03LogP5 * (q11EdgeS005G026082F03LogY ^ 2)) = q11EdgeS005G026082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F03LogY ^ 2) 5 q11EdgeS005G026082F03LogP5 q11EdgeS005G026082F03LogP6 q11EdgeS005G026082F03LogP5_exact hBridge19
def q11EdgeS005G026082F03LogPositive : QI := ⟨((2870062303189 : Rat) / 1099511627776), ((2870062303191 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082F03LogPositive_exact : logPos q11EdgeS005G026082F03LogArgument q11EdgeS005G026082F03LogK = q11EdgeS005G026082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G026082F03LogArgument q11EdgeS005G026082F03LogK q11EdgeS005G026082F03LogDown q11EdgeS005G026082F03LogUp q11EdgeS005G026082F03LogY q11EdgeS005G026082F03LogH0 q11EdgeS005G026082F03LogP6 q11EdgeS005G026082F03LogPositive
    q11EdgeS005G026082F03LogDown_exact q11EdgeS005G026082F03LogUp_exact q11EdgeS005G026082F03LogY_exact q11EdgeS005G026082F03LogH0_exact q11EdgeS005G026082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F03LogDown = N3.frac (934806094033) (1099511627776) := by simp only [q11EdgeS005G026082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082F03LogUp = N3.frac (467403047017) (549755813888) := by simp only [q11EdgeS005G026082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082F03LogY = N3.frac (-164705533743) (2034317721809) := by simp only [q11EdgeS005G026082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G026082F03LogH0 = N3.frac (468382011208284918780558644440252548881481533491100632961449714976096871844596759389150804211326001453103468725892353130860172) (467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385) := by simp only [q11EdgeS005G026082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082F03LogP6 = N3.frac (398564202105124886806610774875836354625469762239755597542051843457055575185535903731785516626195067918533935804048218460392815156747201) (5023719577856243581125300557683999807042650729474614322769551257953210591139348126294348614962560991004418141432592116932144776314676827041316690881) := by simp only [q11EdgeS005G026082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (934806094033 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G026082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2034317721809 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-164705533743 : Int) * 1 < (0 : Int) * 2034317721809 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G026082F03LogY) = N3.frac (164705533743) (2034317721809) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-164705533743) (2034317721809))
  have hInt18 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (950752194084384743812086891300477262395795855906781272558993347535097473317814731216811780998188163897514787395620638166686177436243972465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-164705533743 : Int) * (468382011208284918780558644440252548881481533491100632961449714976096871844596759389150804211326001453103468725892353130860172 : Int) * (950752194084384743812086891300477262395795855906781272558993347535097473317814731216811780998188163897514787395620638166686177436243972465 : Int) = (-77145109151680375891369316224244355537240613622249859892440714048193255764036978205798229851144141235107400400302808186380561753960783796 : Int) * 2034317721809 * 467356786942275819252810684002763705481952107603884957509766694358799334069973463085318740809496837973340274252661025851764385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogH0) = N3.frac (-77145109151680375891369316224244355537240613622249859892440714048193255764036978205798229851144141235107400400302808186380561753960783796) (950752194084384743812086891300477262395795855906781272558993347535097473317814731216811780998188163897514787395620638166686177436243972465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (950752194084384743812086891300477262395795855906781272558993347535097473317814731216811780998188163897514787395620638166686177436243972465 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (950752194084384743812086891300477262395795855906781272558993347535097473317814731216811780998188163897514787395620638166686177436243972465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-77145109151680375891369316224244355537240613622249859892440714048193255764036978205798229851144141235107400400302808186380561753960783796 : Int) * (950752194084384743812086891300477262395795855906781272558993347535097473317814731216811780998188163897514787395620638166686177436243972465 : Int) = (-154290218303360751782738632448488711074481227244499719784881428096386511528073956411596459702288282470214800800605616372761123507921567592 : Int) * 1 * 950752194084384743812086891300477262395795855906781272558993347535097473317814731216811780998188163897514787395620638166686177436243972465 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogH0)) = N3.frac (-154290218303360751782738632448488711074481227244499719784881428096386511528073956411596459702288282470214800800605616372761123507921567592) (950752194084384743812086891300477262395795855906781272558993347535097473317814731216811780998188163897514787395620638166686177436243972465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5023719577856243581125300557683999807042650729474614322769551257953210591139348126294348614962560991004418141432592116932144776314676827041316690881 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10219841766631784646061401103078111676793800825681289376595474910392625462083808841940472083742271605048321256132780746858933295592633265676776096508722605123729 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (164705533743 : Int) * (398564202105124886806610774875836354625469762239755597542051843457055575185535903731785516626195067918533935804048218460392815156747201 : Int) * (10219841766631784646061401103078111676793800825681289376595474910392625462083808841940472083742271605048321256132780746858933295592633265676776096508722605123729 : Int) = (65645729638577518677155286496779441342111424051806252827035547763971420810147557277633599030314459276756267938664259681627264325834387948426303343 : Int) * 2034317721809 * 5023719577856243581125300557683999807042650729474614322769551257953210591139348126294348614962560991004418141432592116932144776314676827041316690881 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G026082F03LogY) * q11EdgeS005G026082F03LogP6) = N3.frac (65645729638577518677155286496779441342111424051806252827035547763971420810147557277633599030314459276756267938664259681627264325834387948426303343) (10219841766631784646061401103078111676793800825681289376595474910392625462083808841940472083742271605048321256132780746858933295592633265676776096508722605123729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2034317721809 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-164705533743 : Int) * (-164705533743 : Int) * (4138448593266159914232481 : Int) = (27127912845566511590049 : Int) * 2034317721809 * 2034317721809 := by decide +kernel
  have hBridge37 : (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) = N3.frac (27127912845566511590049) (4138448593266159914232481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G026082F03LogY ^ 2) = (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogY) := pow_two q11EdgeS005G026082F03LogY
  have hBridge39 : (q11EdgeS005G026082F03LogY ^ 2) = N3.frac (27127912845566511590049) (4138448593266159914232481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4138448593266159914232481 - (27127912845566511590049 : Int) * 1) * (4138448593266159914232481 : Int) = (4111320680420593402642432 : Int) * 1 * 4138448593266159914232481 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G026082F03LogY ^ 2)) = N3.frac (4111320680420593402642432) (4138448593266159914232481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (10219841766631784646061401103078111676793800825681289376595474910392625462083808841940472083742271605048321256132780746858933295592633265676776096508722605123729 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4138448593266159914232481 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (10152849759725674708287906904382877394353195816141539366954017463119103459987153485216445464603082755147708280014118995881904395760675755256340522139661723762688 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4111320680420593402642432 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (65645729638577518677155286496779441342111424051806252827035547763971420810147557277633599030314459276756267938664259681627264325834387948426303343 : Int) * 4138448593266159914232481 * (10152849759725674708287906904382877394353195816141539366954017463119103459987153485216445464603082755147708280014118995881904395760675755256340522139661723762688 : Int) = (65645729638577518677155286496779441342111424051806252827035547763971420810147557277633599030314459276756267938664259681627264325834387948426303343 : Int) * 10219841766631784646061401103078111676793800825681289376595474910392625462083808841940472083742271605048321256132780746858933295592633265676776096508722605123729 * (4111320680420593402642432 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G026082F03LogY) * q11EdgeS005G026082F03LogP6) / ((1 : Rat) - (q11EdgeS005G026082F03LogY ^ 2))) = N3.frac (65645729638577518677155286496779441342111424051806252827035547763971420810147557277633599030314459276756267938664259681627264325834387948426303343) (10152849759725674708287906904382877394353195816141539366954017463119103459987153485216445464603082755147708280014118995881904395760675755256340522139661723762688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (10152849759725674708287906904382877394353195816141539366954017463119103459987153485216445464603082755147708280014118995881904395760675755256340522139661723762688 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (5076424879862837354143953452191438697176597908070769683477008731559551729993576742608222732301541377573854140007059497940952197880337877628170261069830861881344 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (65645729638577518677155286496779441342111424051806252827035547763971420810147557277633599030314459276756267938664259681627264325834387948426303343 : Int) * (5076424879862837354143953452191438697176597908070769683477008731559551729993576742608222732301541377573854140007059497940952197880337877628170261069830861881344 : Int) = (65645729638577518677155286496779441342111424051806252827035547763971420810147557277633599030314459276756267938664259681627264325834387948426303343 : Int) * 1 * 10152849759725674708287906904382877394353195816141539366954017463119103459987153485216445464603082755147708280014118995881904395760675755256340522139661723762688 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G026082F03LogY) * q11EdgeS005G026082F03LogP6) / ((1 : Rat) - (q11EdgeS005G026082F03LogY ^ 2)))) = N3.frac (65645729638577518677155286496779441342111424051806252827035547763971420810147557277633599030314459276756267938664259681627264325834387948426303343) (5076424879862837354143953452191438697176597908070769683477008731559551729993576742608222732301541377573854140007059497940952197880337877628170261069830861881344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G026082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G026082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G026082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G026082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((467403047017 : Int) * 1099511627776 - (934806094033 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G026082F03LogUp - q11EdgeS005G026082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (934806094033 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (934806094033 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (934806094033 : Int) = (1 : Int) * 1099511627776 * (934806094033 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082F03LogUp - q11EdgeS005G026082F03LogDown) / q11EdgeS005G026082F03LogDown) = N3.frac (1) (934806094033) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (950752194084384743812086891300477262395795855906781272558993347535097473317814731216811780998188163897514787395620638166686177436243972465 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (5076424879862837354143953452191438697176597908070769683477008731559551729993576742608222732301541377573854140007059497940952197880337877628170261069830861881344 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (39886195484636579211131062838647018334958983563413190370176497176539335021378102977636035753797825109508853957198324626678910126202654752792766336977242486210560 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-154290218303360751782738632448488711074481227244499719784881428096386511528073956411596459702288282470214800800605616372761123507921567592 : Int) * 5076424879862837354143953452191438697176597908070769683477008731559551729993576742608222732301541377573854140007059497940952197880337877628170261069830861881344 - (65645729638577518677155286496779441342111424051806252827035547763971420810147557277633599030314459276756267938664259681627264325834387948426303343 : Int) * 950752194084384743812086891300477262395795855906781272558993347535097473317814731216811780998188163897514787395620638166686177436243972465) * (39886195484636579211131062838647018334958983563413190370176497176539335021378102977636035753797825109508853957198324626678910126202654752792766336977242486210560 : Int) = (-6472822094870056810481592361840983091278449100841665044767432696008083137558424979222056667516988899137602136893863286399757571597633735302682399988301885192223 : Int) * 950752194084384743812086891300477262395795855906781272558993347535097473317814731216811780998188163897514787395620638166686177436243972465 * 5076424879862837354143953452191438697176597908070769683477008731559551729993576742608222732301541377573854140007059497940952197880337877628170261069830861881344 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F03LogY) * q11EdgeS005G026082F03LogP6) / ((1 : Rat) - (q11EdgeS005G026082F03LogY ^ 2))))) = N3.frac (-6472822094870056810481592361840983091278449100841665044767432696008083137558424979222056667516988899137602136893863286399757571597633735302682399988301885192223) (39886195484636579211131062838647018334958983563413190370176497176539335021378102977636035753797825109508853957198324626678910126202654752792766336977242486210560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G026082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (39886195484636579211131062838647018334958983563413190370176497176539335021378102977636035753797825109508853957198324626678910126202654752792766336977242486210560 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (3803844021285684510338884624352170785423181873647040402429246633199628355157671258700946402911932478857884784431297743480578434582009768752361901948665856000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-6472822094870056810481592361840983091278449100841665044767432696008083137558424979222056667516988899137602136893863286399757571597633735302682399988301885192223 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 39886195484636579211131062838647018334958983563413190370176497176539335021378102977636035753797825109508853957198324626678910126202654752792766336977242486210560) * (3803844021285684510338884624352170785423181873647040402429246633199628355157671258700946402911932478857884784431297743480578434582009768752361901948665856000000000000000000000 : Int) = (9929198615921459989369773995484902478481970834598109442946759440857614488667453906902119927904429859685688318270103733852989457729774154781765955229568891003832448062671804433 : Int) * 39886195484636579211131062838647018334958983563413190370176497176539335021378102977636035753797825109508853957198324626678910126202654752792766336977242486210560 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F03LogY) * q11EdgeS005G026082F03LogP6) / ((1 : Rat) - (q11EdgeS005G026082F03LogY ^ 2))))) + ((q11EdgeS005G026082F03LogK : Rat) * L2.lo)) = N3.frac (9929198615921459989369773995484902478481970834598109442946759440857614488667453906902119927904429859685688318270103733852989457729774154781765955229568891003832448062671804433) (3803844021285684510338884624352170785423181873647040402429246633199628355157671258700946402911932478857884784431297743480578434582009768752361901948665856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (950752194084384743812086891300477262395795855906781272558993347535097473317814731216811780998188163897514787395620638166686177436243972465 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5076424879862837354143953452191438697176597908070769683477008731559551729993576742608222732301541377573854140007059497940952197880337877628170261069830861881344 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (279203368392456054477917439870529128344712884943892332591235480235775345149646720843452250276584775766561977700388272386752370883418583269549364358840697403473920 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-154290218303360751782738632448488711074481227244499719784881428096386511528073956411596459702288282470214800800605616372761123507921567592 : Int) * 5076424879862837354143953452191438697176597908070769683477008731559551729993576742608222732301541377573854140007059497940952197880337877628170261069830861881344 + (65645729638577518677155286496779441342111424051806252827035547763971420810147557277633599030314459276756267938664259681627264325834387948426303343 : Int) * 950752194084384743812086891300477262395795855906781272558993347535097473317814731216811780998188163897514787395620638166686177436243972465) * (279203368392456054477917439870529128344712884943892332591235480235775345149646720843452250276584775766561977700388272386752370883418583269549364358840697403473920 : Int) = (-45309754664083176643110903005832394557434497967344023056726330184245608052654937998265280441318382598069880367736599815325049932618457148042935017243786302977831 : Int) * 950752194084384743812086891300477262395795855906781272558993347535097473317814731216811780998188163897514787395620638166686177436243972465 * 5076424879862837354143953452191438697176597908070769683477008731559551729993576742608222732301541377573854140007059497940952197880337877628170261069830861881344 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F03LogY) * q11EdgeS005G026082F03LogP6) / ((1 : Rat) - (q11EdgeS005G026082F03LogY ^ 2))))) = N3.frac (-45309754664083176643110903005832394557434497967344023056726330184245608052654937998265280441318382598069880367736599815325049932618457148042935017243786302977831) (279203368392456054477917439870529128344712884943892332591235480235775345149646720843452250276584775766561977700388272386752370883418583269549364358840697403473920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (279203368392456054477917439870529128344712884943892332591235480235775345149646720843452250276584775766561977700388272386752370883418583269549364358840697403473920 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (934806094033 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (279203368392456054477917439870529128344712884943892332591235480235775345149646720843452250276584775766561977700388272386752370883418583269549364358840697403473920 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-45309754664083176643110903005832394557434497967344023056726330184245608052654937998265280441318382598069880367736599815325049932618457148042935017243786302977831 : Int) * 934806094033 + (1 : Int) * 279203368392456054477917439870529128344712884943892332591235480235775345149646720843452250276584775766561977700388272386752370883418583269549364358840697403473920) * (279203368392456054477917439870529128344712884943892332591235480235775345149646720843452250276584775766561977700388272386752370883418583269549364358840697403473920 : Int) = (-45309754663784501473816810049383169299915258159257600835267170120957570482216003626785710383461414414497785655109830340944938671028619139080453939351083253495591 : Int) * 279203368392456054477917439870529128344712884943892332591235480235775345149646720843452250276584775766561977700388272386752370883418583269549364358840697403473920 * 934806094033 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F03LogY) * q11EdgeS005G026082F03LogP6) / ((1 : Rat) - (q11EdgeS005G026082F03LogY ^ 2))))) + ((q11EdgeS005G026082F03LogUp - q11EdgeS005G026082F03LogDown) / q11EdgeS005G026082F03LogDown)) = N3.frac (-45309754663784501473816810049383169299915258159257600835267170120957570482216003626785710383461414414497785655109830340944938671028619139080453939351083253495591) (279203368392456054477917439870529128344712884943892332591235480235775345149646720843452250276584775766561977700388272386752370883418583269549364358840697403473920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G026082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (279203368392456054477917439870529128344712884943892332591235480235775345149646720843452250276584775766561977700388272386752370883418583269549364358840697403473920 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (26626908148999791572372192370465195497962273115529282817004726432397398486103698810906624820383527352005193491019084204364049042074068381266533313640660992000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-45309754663784501473816810049383169299915258159257600835267170120957570482216003626785710383461414414497785655109830340944938671028619139080453939351083253495591 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 279203368392456054477917439870529128344712884943892332591235480235775345149646720843452250276584775766561977700388272386752370883418583269549364358840697403473920) * (26626908148999791572372192370465195497962273115529282817004726432397398486103698810906624820383527352005193491019084204364049042074068381266533313640660992000000000000000000000 : Int) = (69504390311479392460595050769171136250144513015392730283622512456211524840916195249612579255706613147861848858408070780269992007727457674626968729310677942052325284158597306249 : Int) * 279203368392456054477917439870529128344712884943892332591235480235775345149646720843452250276584775766561977700388272386752370883418583269549364358840697403473920 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F03LogY) * q11EdgeS005G026082F03LogP6) / ((1 : Rat) - (q11EdgeS005G026082F03LogY ^ 2))))) + ((q11EdgeS005G026082F03LogUp - q11EdgeS005G026082F03LogDown) / q11EdgeS005G026082F03LogDown)) + ((q11EdgeS005G026082F03LogK : Rat) * L2.hi)) = N3.frac (69504390311479392460595050769171136250144513015392730283622512456211524840916195249612579255706613147861848858408070780269992007727457674626968729310677942052325284158597306249) (26626908148999791572372192370465195497962273115529282817004726432397398486103698810906624820383527352005193491019084204364049042074068381266533313640660992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3803844021285684510338884624352170785423181873647040402429246633199628355157671258700946402911932478857884784431297743480578434582009768752361901948665856000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2870062303189 : Int) * 3803844021285684510338884624352170785423181873647040402429246633199628355157671258700946402911932478857884784431297743480578434582009768752361901948665856000000000000000000000 ≤ (9929198615921459989369773995484902478481970834598109442946759440857614488667453906902119927904429859685688318270103733852989457729774154781765955229568891003832448062671804433 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (9929198615921459989369773995484902478481970834598109442946759440857614488667453906902119927904429859685688318270103733852989457729774154781765955229568891003832448062671804433 : Int) * 1099511627776 < ((2870062303189 : Int)+1) * 3803844021285684510338884624352170785423181873647040402429246633199628355157671258700946402911932478857884784431297743480578434582009768752361901948665856000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F03LogY) * q11EdgeS005G026082F03LogP6) / ((1 : Rat) - (q11EdgeS005G026082F03LogY ^ 2))))) + ((q11EdgeS005G026082F03LogK : Rat) * L2.lo))) = N3.frac (2870062303189) 1099511627776 := root129_rdn_cert (2870062303189 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (26626908148999791572372192370465195497962273115529282817004726432397398486103698810906624820383527352005193491019084204364049042074068381266533313640660992000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2870062303191 : Int)-1) * 26626908148999791572372192370465195497962273115529282817004726432397398486103698810906624820383527352005193491019084204364049042074068381266533313640660992000000000000000000000 < (69504390311479392460595050769171136250144513015392730283622512456211524840916195249612579255706613147861848858408070780269992007727457674626968729310677942052325284158597306249 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (69504390311479392460595050769171136250144513015392730283622512456211524840916195249612579255706613147861848858408070780269992007727457674626968729310677942052325284158597306249 : Int) * 1099511627776 ≤ (2870062303191 : Int) * 26626908148999791572372192370465195497962273115529282817004726432397398486103698810906624820383527352005193491019084204364049042074068381266533313640660992000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F03LogY) * q11EdgeS005G026082F03LogP6) / ((1 : Rat) - (q11EdgeS005G026082F03LogY ^ 2))))) + ((q11EdgeS005G026082F03LogUp - q11EdgeS005G026082F03LogDown) / q11EdgeS005G026082F03LogDown)) + ((q11EdgeS005G026082F03LogK : Rat) * L2.hi))) = N3.frac (2870062303191) 1099511627776 := root129_rup_cert (2870062303191 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G026082F03LogPositive.lo = N3.frac (2870062303189) (1099511627776) := by simp only [q11EdgeS005G026082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G026082F03LogPositive.hi = N3.frac (2870062303191) (1099511627776) := by simp only [q11EdgeS005G026082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2870062303189 : Int) * 1099511627776 = (2870062303189 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F03LogY) * q11EdgeS005G026082F03LogP6) / ((1 : Rat) - (q11EdgeS005G026082F03LogY ^ 2))))) + ((q11EdgeS005G026082F03LogK : Rat) * L2.lo))) = q11EdgeS005G026082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2870062303191 : Int) * 1099511627776 = (2870062303191 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G026082F03LogY * q11EdgeS005G026082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F03LogY) * q11EdgeS005G026082F03LogP6) / ((1 : Rat) - (q11EdgeS005G026082F03LogY ^ 2))))) + ((q11EdgeS005G026082F03LogUp - q11EdgeS005G026082F03LogDown) / q11EdgeS005G026082F03LogDown)) + ((q11EdgeS005G026082F03LogK : Rat) * L2.hi))) = q11EdgeS005G026082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G026082F03LogValue : QI := ⟨((2870062303189 : Rat) / 1099511627776), ((2870062303191 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082F03LogValue_exact : logI q11EdgeS005G026082F03LogArgument = q11EdgeS005G026082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G026082F03LogArgument q11EdgeS005G026082F03LogK q11EdgeS005G026082F03LogPositive q11EdgeS005G026082F03LogValue q11EdgeS005G026082F03LogK_exact q11EdgeS005G026082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F03LogArgument = N3.frac (1897887661553456036819297884462647908588794921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 139517540416232055270338490418914648025000000 < (1897887661553456036819297884462647908588794921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G026082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082F03LogPositive.lo = N3.frac (2870062303189) (1099511627776) := by simp only [q11EdgeS005G026082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G026082F03LogPositive.hi = N3.frac (2870062303191) (1099511627776) := by simp only [q11EdgeS005G026082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G026082F03LogValue.lo = N3.frac (2870062303189) (1099511627776) := by simp only [q11EdgeS005G026082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G026082F03LogValue.hi = N3.frac (2870062303191) (1099511627776) := by simp only [q11EdgeS005G026082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2870062303189 : Int) * 1099511627776 = (2870062303189 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082F03LogPositive.lo = q11EdgeS005G026082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2870062303191 : Int) * 1099511627776 = (2870062303191 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G026082F03LogPositive.hi = q11EdgeS005G026082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G026082F03AtanMagnitude : Rat := ((42762764663703251216589 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082F03AtanReduced : Rat := ((8320674243725000000000 : Rat) / 42762764663703251216589)
def q11EdgeS005G026082F03AtanRatio : Rat := ((-9480067688803251216589 : Rat) / 179371732898538004866356)
def q11EdgeS005G026082F03AtanDown : Rat := ((-14527713603 : Rat) / 274877906944)
def q11EdgeS005G026082F03AtanUp : Rat := ((-58110854411 : Rat) / 1099511627776)
def q11EdgeS005G026082F03AtanIndex : Nat := 1
theorem q11EdgeS005G026082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G026082F03AtanArgument = q11EdgeS005G026082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G026082F03AtanArgument = N3.frac (42762764663703251216589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8320674243725000000000 ≤ (42762764663703251216589 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G026082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G026082F03AtanMagnitude = N3.frac (42762764663703251216589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (42762764663703251216589 : Int) * 8320674243725000000000 = (42762764663703251216589 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082F03AtanArgument = q11EdgeS005G026082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G026082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082F03AtanMagnitude = q11EdgeS005G026082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G026082F03AtanMagnitude = N3.frac (42762764663703251216589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8320674243725000000000 < (42762764663703251216589 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G026082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (42762764663703251216589 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (42762764663703251216589 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8320674243725000000000 * (42762764663703251216589 : Int) = (8320674243725000000000 : Int) * 1 * (42762764663703251216589 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G026082F03AtanMagnitude) = N3.frac (8320674243725000000000) (42762764663703251216589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G026082F03AtanReduced = N3.frac (8320674243725000000000) (42762764663703251216589) := by simp only [q11EdgeS005G026082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (42762764663703251216589 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (42762764663703251216589 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8320674243725000000000 : Int) * 42762764663703251216589 = (8320674243725000000000 : Int) * 42762764663703251216589 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G026082F03AtanMagnitude) = q11EdgeS005G026082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G026082F03AtanIndex_exact : atIdx q11EdgeS005G026082F03AtanReduced = q11EdgeS005G026082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G026082F03AtanReduced = N3.frac (8320674243725000000000) (42762764663703251216589) := by simp only [q11EdgeS005G026082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (42762764663703251216589 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 42762764663703251216589 ≤ (8320674243725000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (42762764663703251216589 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (8320674243725000000000 : Int) * 8 < (3 : Int) * 42762764663703251216589 := by decide +kernel
  have hBridge25 : q11EdgeS005G026082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G026082F03AtanIndex]
theorem q11EdgeS005G026082F03AtanRatio_exact : (q11EdgeS005G026082F03AtanReduced - (q11EdgeS005G026082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082F03AtanReduced * ((q11EdgeS005G026082F03AtanIndex : Rat) / 4)) = q11EdgeS005G026082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G026082F03AtanReduced = N3.frac (8320674243725000000000) (42762764663703251216589) := by simp only [q11EdgeS005G026082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G026082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G026082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G026082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G026082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (42762764663703251216589 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (171051058654813004866356 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8320674243725000000000 : Int) * 4 - (1 : Int) * 42762764663703251216589) * (171051058654813004866356 : Int) = (-9480067688803251216589 : Int) * 42762764663703251216589 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082F03AtanReduced - ((q11EdgeS005G026082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-9480067688803251216589) (171051058654813004866356) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (42762764663703251216589 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (42762764663703251216589 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8320674243725000000000 : Int) * (1 : Int) * (42762764663703251216589 : Int) = (2080168560931250000000 : Int) * 42762764663703251216589 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082F03AtanReduced * ((q11EdgeS005G026082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2080168560931250000000) (42762764663703251216589) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (42762764663703251216589 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42762764663703251216589 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 42762764663703251216589 + (2080168560931250000000 : Int) * 1) * (42762764663703251216589 : Int) = (44842933224634501216589 : Int) * 1 * 42762764663703251216589 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G026082F03AtanReduced * ((q11EdgeS005G026082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (44842933224634501216589) (42762764663703251216589) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (171051058654813004866356 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (42762764663703251216589 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (179371732898538004866356 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44842933224634501216589 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-9480067688803251216589 : Int) * 42762764663703251216589 * (179371732898538004866356 : Int) = (-9480067688803251216589 : Int) * 171051058654813004866356 * (44842933224634501216589 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G026082F03AtanReduced - ((q11EdgeS005G026082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082F03AtanReduced * ((q11EdgeS005G026082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-9480067688803251216589) (179371732898538004866356) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G026082F03AtanRatio = N3.frac (-9480067688803251216589) (179371732898538004866356) := by simp only [q11EdgeS005G026082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (179371732898538004866356 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (179371732898538004866356 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-9480067688803251216589 : Int) * 179371732898538004866356 = (-9480067688803251216589 : Int) * 179371732898538004866356 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082F03AtanReduced - ((q11EdgeS005G026082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082F03AtanReduced * ((q11EdgeS005G026082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082F03AtanDown_exact : rdn q11EdgeS005G026082F03AtanRatio = q11EdgeS005G026082F03AtanDown := by
  have hBridge1 : q11EdgeS005G026082F03AtanRatio = N3.frac (-9480067688803251216589) (179371732898538004866356) := by simp only [q11EdgeS005G026082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (179371732898538004866356 : Nat) := by decide +kernel
  have hInt3 : (-58110854412 : Int) * 179371732898538004866356 ≤ (-9480067688803251216589 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-9480067688803251216589 : Int) * 1099511627776 < ((-58110854412 : Int)+1) * 179371732898538004866356 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G026082F03AtanRatio) = N3.frac (-58110854412) 1099511627776 := root129_rdn_cert (-58110854412 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082F03AtanDown = N3.frac (-14527713603) (274877906944) := by simp only [q11EdgeS005G026082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-58110854412 : Int) * 274877906944 = (-14527713603 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G026082F03AtanRatio) = q11EdgeS005G026082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G026082F03AtanUp_exact : rup q11EdgeS005G026082F03AtanRatio = q11EdgeS005G026082F03AtanUp := by
  have hBridge1 : q11EdgeS005G026082F03AtanRatio = N3.frac (-9480067688803251216589) (179371732898538004866356) := by simp only [q11EdgeS005G026082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (179371732898538004866356 : Nat) := by decide +kernel
  have hInt3 : ((-58110854411 : Int)-1) * 179371732898538004866356 < (-9480067688803251216589 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-9480067688803251216589 : Int) * 1099511627776 ≤ (-58110854411 : Int) * 179371732898538004866356 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G026082F03AtanRatio) = N3.frac (-58110854411) 1099511627776 := root129_rup_cert (-58110854411 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082F03AtanUp = N3.frac (-58110854411) (1099511627776) := by simp only [q11EdgeS005G026082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-58110854411 : Int) * 1099511627776 = (-58110854411 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G026082F03AtanRatio) = q11EdgeS005G026082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G026082F03AtanH0 : Rat := ((947229470240264614559706924810969430729869167745745674888821645964493971736362698708129801739885850669478023233107557 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G026082F03AtanH1 : Rat := ((12527153179937609028456440361064847672180958639036128177714768688703830835537851386473430901001 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G026082F03AtanH2 : Rat := ((33148528001018078375858286956268373014288871645242142866971376878895317 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G026082F03AtanH3 : Rat := ((62662776345572439852807543053220102708269847351 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G026082F03AtanH4 : Rat := ((829237010822280436436015 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G026082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082F03AtanP1 : Rat := ((211054462530791241609 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G026082F03AtanP2 : Rat := ((44543986154161164145938360884823812908881 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G026082F03AtanP3 : Rat := ((9401207056745491277096019440619810446710485976136467972829529 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G026082F03AtanP4 : Rat := ((1984166702502101498686425139064030263170652122983714867619025040930446974808672161 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G026082F03AtanP5 : Rat := ((418767236968073393254982945847941372862627509545387241555472331248838836753305850244265423557823147049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G026082F03AtanP6 : Rat := ((88382694123801222845398855553562524009812461551895643233829849111546227967691688644582482240675550293978809065378494361841 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G026082F03AtanH6_exact : hsum (-q11EdgeS005G026082F03AtanDown ^ 2) 6 0 = q11EdgeS005G026082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G026082F03AtanDown = N3.frac (-14527713603) (274877906944) := by simp only [q11EdgeS005G026082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14527713603 : Int) * (-14527713603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (211054462530791241609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F03AtanDown ^ 2) = (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) := pow_two q11EdgeS005G026082F03AtanDown
  have hBridge8 : (q11EdgeS005G026082F03AtanDown ^ 2) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F03AtanDown ^ 2)) = N3.frac (-211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G026082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G026082F03AtanH5_exact : hsum (-q11EdgeS005G026082F03AtanDown ^ 2) 5 1 = q11EdgeS005G026082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G026082F03AtanDown = N3.frac (-14527713603) (274877906944) := by simp only [q11EdgeS005G026082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14527713603 : Int) * (-14527713603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (211054462530791241609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F03AtanDown ^ 2) = (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) := pow_two q11EdgeS005G026082F03AtanDown
  have hBridge8 : (q11EdgeS005G026082F03AtanDown ^ 2) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F03AtanDown ^ 2)) = N3.frac (-211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-211054462530791241609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH6)) = q11EdgeS005G026082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F03AtanDown ^ 2) 5 0 q11EdgeS005G026082F03AtanH6 q11EdgeS005G026082F03AtanH5 q11EdgeS005G026082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f455dfd8a7dcc8be : q11EdgeS005G026082F03AtanH4 = N3.frac (829237010822280436436015) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F03AtanH4_exact : hsum (-q11EdgeS005G026082F03AtanDown ^ 2) 4 2 = q11EdgeS005G026082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G026082F03AtanDown = N3.frac (-14527713603) (274877906944) := by simp only [q11EdgeS005G026082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14527713603 : Int) * (-14527713603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (211054462530791241609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F03AtanDown ^ 2) = (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) := pow_two q11EdgeS005G026082F03AtanDown
  have hBridge8 : (q11EdgeS005G026082F03AtanDown ^ 2) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F03AtanDown ^ 2)) = N3.frac (-211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F03AtanH4 = N3.frac (829237010822280436436015) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f455dfd8a7dcc8be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-211054462530791241609 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-211054462530791241609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH5) = N3.frac (-211054462530791241609) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-211054462530791241609 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829237010822280436436015 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH5)) = N3.frac (829237010822280436436015) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829237010822280436436015 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829237010822280436436015 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH5)) = q11EdgeS005G026082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F03AtanDown ^ 2) 4 1 q11EdgeS005G026082F03AtanH5 q11EdgeS005G026082F03AtanH4 q11EdgeS005G026082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3f29dd98636261de : q11EdgeS005G026082F03AtanH3 = N3.frac (62662776345572439852807543053220102708269847351) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F03AtanH3_exact : hsum (-q11EdgeS005G026082F03AtanDown ^ 2) 3 3 = q11EdgeS005G026082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G026082F03AtanDown = N3.frac (-14527713603) (274877906944) := by simp only [q11EdgeS005G026082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14527713603 : Int) * (-14527713603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (211054462530791241609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F03AtanDown ^ 2) = (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) := pow_two q11EdgeS005G026082F03AtanDown
  have hBridge8 : (q11EdgeS005G026082F03AtanDown ^ 2) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F03AtanDown ^ 2)) = N3.frac (-211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F03AtanH3 = N3.frac (62662776345572439852807543053220102708269847351) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3f29dd98636261de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F03AtanH4 = N3.frac (829237010822280436436015) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f455dfd8a7dcc8be
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-211054462530791241609 : Int) * (829237010822280436436015 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-19446019069970701965291371793954756081572015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH4) = N3.frac (-19446019069970701965291371793954756081572015) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-19446019069970701965291371793954756081572015 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62662776345572439852807543053220102708269847351 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH4)) = N3.frac (62662776345572439852807543053220102708269847351) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62662776345572439852807543053220102708269847351 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62662776345572439852807543053220102708269847351 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH4)) = q11EdgeS005G026082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F03AtanDown ^ 2) 3 2 q11EdgeS005G026082F03AtanH4 q11EdgeS005G026082F03AtanH3 q11EdgeS005G026082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c1515460fa1f4886 : q11EdgeS005G026082F03AtanH2 = N3.frac (33148528001018078375858286956268373014288871645242142866971376878895317) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F03AtanH2_exact : hsum (-q11EdgeS005G026082F03AtanDown ^ 2) 2 4 = q11EdgeS005G026082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G026082F03AtanDown = N3.frac (-14527713603) (274877906944) := by simp only [q11EdgeS005G026082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14527713603 : Int) * (-14527713603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (211054462530791241609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F03AtanDown ^ 2) = (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) := pow_two q11EdgeS005G026082F03AtanDown
  have hBridge8 : (q11EdgeS005G026082F03AtanDown ^ 2) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F03AtanDown ^ 2)) = N3.frac (-211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F03AtanH2 = N3.frac (33148528001018078375858286956268373014288871645242142866971376878895317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c1515460fa1f4886
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F03AtanH3 = N3.frac (62662776345572439852807543053220102708269847351) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3f29dd98636261de
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-211054462530791241609 : Int) * (62662776345572439852807543053220102708269847351 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-13225258582301970234295126187962395126418056665568485949654189627759 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH3) = N3.frac (-13225258582301970234295126187962395126418056665568485949654189627759) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-13225258582301970234295126187962395126418056665568485949654189627759 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33148528001018078375858286956268373014288871645242142866971376878895317 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH3)) = N3.frac (33148528001018078375858286956268373014288871645242142866971376878895317) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33148528001018078375858286956268373014288871645242142866971376878895317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33148528001018078375858286956268373014288871645242142866971376878895317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH3)) = q11EdgeS005G026082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F03AtanDown ^ 2) 2 3 q11EdgeS005G026082F03AtanH3 q11EdgeS005G026082F03AtanH2 q11EdgeS005G026082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_322ffdeeab49df00 : q11EdgeS005G026082F03AtanH1 = N3.frac (12527153179937609028456440361064847672180958639036128177714768688703830835537851386473430901001) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F03AtanH1_exact : hsum (-q11EdgeS005G026082F03AtanDown ^ 2) 1 5 = q11EdgeS005G026082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G026082F03AtanDown = N3.frac (-14527713603) (274877906944) := by simp only [q11EdgeS005G026082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14527713603 : Int) * (-14527713603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (211054462530791241609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F03AtanDown ^ 2) = (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) := pow_two q11EdgeS005G026082F03AtanDown
  have hBridge8 : (q11EdgeS005G026082F03AtanDown ^ 2) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F03AtanDown ^ 2)) = N3.frac (-211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F03AtanH1 = N3.frac (12527153179937609028456440361064847672180958639036128177714768688703830835537851386473430901001) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_322ffdeeab49df00
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F03AtanH2 = N3.frac (33148528001018078375858286956268373014288871645242142866971376878895317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c1515460fa1f4886
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-211054462530791241609 : Int) * (33148528001018078375858286956268373014288871645242142866971376878895317 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-6996144760941754319061693178973933298695555315346375401285493106385990334767574538765645053 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH2) = N3.frac (-6996144760941754319061693178973933298695555315346375401285493106385990334767574538765645053) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-6996144760941754319061693178973933298695555315346375401285493106385990334767574538765645053 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12527153179937609028456440361064847672180958639036128177714768688703830835537851386473430901001 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH2)) = N3.frac (12527153179937609028456440361064847672180958639036128177714768688703830835537851386473430901001) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12527153179937609028456440361064847672180958639036128177714768688703830835537851386473430901001 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12527153179937609028456440361064847672180958639036128177714768688703830835537851386473430901001 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH2)) = q11EdgeS005G026082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F03AtanDown ^ 2) 1 4 q11EdgeS005G026082F03AtanH2 q11EdgeS005G026082F03AtanH1 q11EdgeS005G026082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6ee8cec0adbd7c56 : q11EdgeS005G026082F03AtanH0 = N3.frac (947229470240264614559706924810969430729869167745745674888821645964493971736362698708129801739885850669478023233107557) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F03AtanH0_exact : hsum (-q11EdgeS005G026082F03AtanDown ^ 2) 0 6 = q11EdgeS005G026082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G026082F03AtanDown = N3.frac (-14527713603) (274877906944) := by simp only [q11EdgeS005G026082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-14527713603 : Int) * (-14527713603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (211054462530791241609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F03AtanDown ^ 2) = (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) := pow_two q11EdgeS005G026082F03AtanDown
  have hBridge8 : (q11EdgeS005G026082F03AtanDown ^ 2) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F03AtanDown ^ 2)) = N3.frac (-211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F03AtanH0 = N3.frac (947229470240264614559706924810969430729869167745745674888821645964493971736362698708129801739885850669478023233107557) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6ee8cec0adbd7c56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F03AtanH1 = N3.frac (12527153179937609028456440361064847672180958639036128177714768688703830835537851386473430901001) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_322ffdeeab49df00
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-211054462530791241609 : Int) * (12527153179937609028456440361064847672180958639036128177714768688703830835537851386473430901001 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-881303860477541485757477598736276454862058449829135558684164075168708390288931629025980018282431937431462783650203 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH1) = N3.frac (-881303860477541485757477598736276454862058449829135558684164075168708390288931629025980018282431937431462783650203) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-881303860477541485757477598736276454862058449829135558684164075168708390288931629025980018282431937431462783650203 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947229470240264614559706924810969430729869167745745674888821645964493971736362698708129801739885850669478023233107557 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH1)) = N3.frac (947229470240264614559706924810969430729869167745745674888821645964493971736362698708129801739885850669478023233107557) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947229470240264614559706924810969430729869167745745674888821645964493971736362698708129801739885850669478023233107557 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947229470240264614559706924810969430729869167745745674888821645964493971736362698708129801739885850669478023233107557 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082F03AtanDown ^ 2)) * q11EdgeS005G026082F03AtanH1)) = q11EdgeS005G026082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F03AtanDown ^ 2) 0 5 q11EdgeS005G026082F03AtanH1 q11EdgeS005G026082F03AtanH0 q11EdgeS005G026082F03AtanH1_exact hBridge33
theorem q11EdgeS005G026082F03AtanP0_exact : (q11EdgeS005G026082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G026082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ea27e0ed609a1265 : q11EdgeS005G026082F03AtanP1 = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F03AtanP1_exact : (q11EdgeS005G026082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G026082F03AtanP1 = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ea27e0ed609a1265
  have hBridge2 : q11EdgeS005G026082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F03AtanDown = N3.frac (-14527713603) (274877906944) := by simp only [q11EdgeS005G026082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14527713603 : Int) * (-14527713603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (211054462530791241609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F03AtanDown ^ 2) = (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) := pow_two q11EdgeS005G026082F03AtanDown
  have hBridge10 : (q11EdgeS005G026082F03AtanDown ^ 2) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (211054462530791241609 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (211054462530791241609 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F03AtanP0 * (q11EdgeS005G026082F03AtanDown ^ 2)) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (211054462530791241609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (211054462530791241609 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F03AtanP0 * (q11EdgeS005G026082F03AtanDown ^ 2)) = q11EdgeS005G026082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F03AtanDown ^ 2) 0 q11EdgeS005G026082F03AtanP0 q11EdgeS005G026082F03AtanP1 q11EdgeS005G026082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_622a7fec8df4d1e7 : q11EdgeS005G026082F03AtanP2 = N3.frac (44543986154161164145938360884823812908881) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F03AtanP2_exact : (q11EdgeS005G026082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G026082F03AtanP2 = N3.frac (44543986154161164145938360884823812908881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_622a7fec8df4d1e7
  have hBridge2 : q11EdgeS005G026082F03AtanP1 = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ea27e0ed609a1265
  have hBridge3 : q11EdgeS005G026082F03AtanDown = N3.frac (-14527713603) (274877906944) := by simp only [q11EdgeS005G026082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14527713603 : Int) * (-14527713603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (211054462530791241609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F03AtanDown ^ 2) = (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) := pow_two q11EdgeS005G026082F03AtanDown
  have hBridge10 : (q11EdgeS005G026082F03AtanDown ^ 2) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (211054462530791241609 : Int) * (211054462530791241609 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (44543986154161164145938360884823812908881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F03AtanP1 * (q11EdgeS005G026082F03AtanDown ^ 2)) = N3.frac (44543986154161164145938360884823812908881) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44543986154161164145938360884823812908881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (44543986154161164145938360884823812908881 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F03AtanP1 * (q11EdgeS005G026082F03AtanDown ^ 2)) = q11EdgeS005G026082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F03AtanDown ^ 2) 1 q11EdgeS005G026082F03AtanP1 q11EdgeS005G026082F03AtanP2 q11EdgeS005G026082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a56cbe5f22d081ff : q11EdgeS005G026082F03AtanP3 = N3.frac (9401207056745491277096019440619810446710485976136467972829529) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F03AtanP3_exact : (q11EdgeS005G026082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G026082F03AtanP3 = N3.frac (9401207056745491277096019440619810446710485976136467972829529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a56cbe5f22d081ff
  have hBridge2 : q11EdgeS005G026082F03AtanP2 = N3.frac (44543986154161164145938360884823812908881) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_622a7fec8df4d1e7
  have hBridge3 : q11EdgeS005G026082F03AtanDown = N3.frac (-14527713603) (274877906944) := by simp only [q11EdgeS005G026082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14527713603 : Int) * (-14527713603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (211054462530791241609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F03AtanDown ^ 2) = (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) := pow_two q11EdgeS005G026082F03AtanDown
  have hBridge10 : (q11EdgeS005G026082F03AtanDown ^ 2) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44543986154161164145938360884823812908881 : Int) * (211054462530791241609 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (9401207056745491277096019440619810446710485976136467972829529 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F03AtanP2 * (q11EdgeS005G026082F03AtanDown ^ 2)) = N3.frac (9401207056745491277096019440619810446710485976136467972829529) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9401207056745491277096019440619810446710485976136467972829529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (9401207056745491277096019440619810446710485976136467972829529 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F03AtanP2 * (q11EdgeS005G026082F03AtanDown ^ 2)) = q11EdgeS005G026082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F03AtanDown ^ 2) 2 q11EdgeS005G026082F03AtanP2 q11EdgeS005G026082F03AtanP3 q11EdgeS005G026082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_92f6bfcef7102072 : q11EdgeS005G026082F03AtanP4 = N3.frac (1984166702502101498686425139064030263170652122983714867619025040930446974808672161) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F03AtanP4_exact : (q11EdgeS005G026082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G026082F03AtanP4 = N3.frac (1984166702502101498686425139064030263170652122983714867619025040930446974808672161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_92f6bfcef7102072
  have hBridge2 : q11EdgeS005G026082F03AtanP3 = N3.frac (9401207056745491277096019440619810446710485976136467972829529) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a56cbe5f22d081ff
  have hBridge3 : q11EdgeS005G026082F03AtanDown = N3.frac (-14527713603) (274877906944) := by simp only [q11EdgeS005G026082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14527713603 : Int) * (-14527713603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (211054462530791241609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F03AtanDown ^ 2) = (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) := pow_two q11EdgeS005G026082F03AtanDown
  have hBridge10 : (q11EdgeS005G026082F03AtanDown ^ 2) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9401207056745491277096019440619810446710485976136467972829529 : Int) * (211054462530791241609 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1984166702502101498686425139064030263170652122983714867619025040930446974808672161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F03AtanP3 * (q11EdgeS005G026082F03AtanDown ^ 2)) = N3.frac (1984166702502101498686425139064030263170652122983714867619025040930446974808672161) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1984166702502101498686425139064030263170652122983714867619025040930446974808672161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1984166702502101498686425139064030263170652122983714867619025040930446974808672161 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F03AtanP3 * (q11EdgeS005G026082F03AtanDown ^ 2)) = q11EdgeS005G026082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F03AtanDown ^ 2) 3 q11EdgeS005G026082F03AtanP3 q11EdgeS005G026082F03AtanP4 q11EdgeS005G026082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5f94d633a0d6a21d : q11EdgeS005G026082F03AtanP5 = N3.frac (418767236968073393254982945847941372862627509545387241555472331248838836753305850244265423557823147049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F03AtanP5_exact : (q11EdgeS005G026082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G026082F03AtanP5 = N3.frac (418767236968073393254982945847941372862627509545387241555472331248838836753305850244265423557823147049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5f94d633a0d6a21d
  have hBridge2 : q11EdgeS005G026082F03AtanP4 = N3.frac (1984166702502101498686425139064030263170652122983714867619025040930446974808672161) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_92f6bfcef7102072
  have hBridge3 : q11EdgeS005G026082F03AtanDown = N3.frac (-14527713603) (274877906944) := by simp only [q11EdgeS005G026082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14527713603 : Int) * (-14527713603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (211054462530791241609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F03AtanDown ^ 2) = (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) := pow_two q11EdgeS005G026082F03AtanDown
  have hBridge10 : (q11EdgeS005G026082F03AtanDown ^ 2) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1984166702502101498686425139064030263170652122983714867619025040930446974808672161 : Int) * (211054462530791241609 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (418767236968073393254982945847941372862627509545387241555472331248838836753305850244265423557823147049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F03AtanP4 * (q11EdgeS005G026082F03AtanDown ^ 2)) = N3.frac (418767236968073393254982945847941372862627509545387241555472331248838836753305850244265423557823147049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (418767236968073393254982945847941372862627509545387241555472331248838836753305850244265423557823147049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (418767236968073393254982945847941372862627509545387241555472331248838836753305850244265423557823147049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F03AtanP4 * (q11EdgeS005G026082F03AtanDown ^ 2)) = q11EdgeS005G026082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F03AtanDown ^ 2) 4 q11EdgeS005G026082F03AtanP4 q11EdgeS005G026082F03AtanP5 q11EdgeS005G026082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_73aed0f650786588 : q11EdgeS005G026082F03AtanP6 = N3.frac (88382694123801222845398855553562524009812461551895643233829849111546227967691688644582482240675550293978809065378494361841) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F03AtanP6_exact : (q11EdgeS005G026082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G026082F03AtanP6 = N3.frac (88382694123801222845398855553562524009812461551895643233829849111546227967691688644582482240675550293978809065378494361841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_73aed0f650786588
  have hBridge2 : q11EdgeS005G026082F03AtanP5 = N3.frac (418767236968073393254982945847941372862627509545387241555472331248838836753305850244265423557823147049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5f94d633a0d6a21d
  have hBridge3 : q11EdgeS005G026082F03AtanDown = N3.frac (-14527713603) (274877906944) := by simp only [q11EdgeS005G026082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-14527713603 : Int) * (-14527713603 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (211054462530791241609 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F03AtanDown ^ 2) = (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanDown) := pow_two q11EdgeS005G026082F03AtanDown
  have hBridge10 : (q11EdgeS005G026082F03AtanDown ^ 2) = N3.frac (211054462530791241609) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (418767236968073393254982945847941372862627509545387241555472331248838836753305850244265423557823147049 : Int) * (211054462530791241609 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (88382694123801222845398855553562524009812461551895643233829849111546227967691688644582482240675550293978809065378494361841 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F03AtanP5 * (q11EdgeS005G026082F03AtanDown ^ 2)) = N3.frac (88382694123801222845398855553562524009812461551895643233829849111546227967691688644582482240675550293978809065378494361841) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88382694123801222845398855553562524009812461551895643233829849111546227967691688644582482240675550293978809065378494361841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (88382694123801222845398855553562524009812461551895643233829849111546227967691688644582482240675550293978809065378494361841 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F03AtanP5 * (q11EdgeS005G026082F03AtanDown ^ 2)) = q11EdgeS005G026082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F03AtanDown ^ 2) 5 q11EdgeS005G026082F03AtanP5 q11EdgeS005G026082F03AtanP6 q11EdgeS005G026082F03AtanP5_exact hBridge19
def q11EdgeS005G026082F03AtanSeries : QI := ⟨((-1039757691000177538160952170913164186185511727880774557481039957224521082924146352087503642731583763050971766050202949601487142118545161336760126805791 : Rat) / (385 * 2 ^ 494)), ((-1039757690982268155942091484595867522687290047283975535919682560363846970854835190917570109026083029669461491979905286083195131287652942536034841389281 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS005G026082F03AtanShifted : QI := ⟨((360892991656875894951362432059555833651295972761180986167786421335697420381095903757532605808437878227449324624818781355370680672426370571373758393850335398418688273 : Rat) / (36716461181640625 * 2 ^ 494)), ((360892991658583866739601307169089822639392006728843423021334840475285751157098979399387859356439594280453552965787266034498718721103998698000243315718438772439537391 : Rat) / (36716461181640625 * 2 ^ 494))⟩
def q11EdgeS005G026082F03AtanPositive : QI := ⟨((2588947625630879930697851635201437810713966756922607887250528190946763967146548537307759167788120770230655867665625130846081755378913662948785626748632720529073350929 : Rat) / (36716461181640625 * 2 ^ 494)), ((2588947625632587902495480144622469120085515251308007582133086065437336781462245170992237609769291312562928204207214274969713960368854896933339826284848683198742025967 : Rat) / (36716461181640625 * 2 ^ 494))⟩
def q11EdgeS005G026082F03AtanValue : QI := ⟨((757904387873 : Rat) / 549755813888), ((378952193937 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_2b89e16707dffb4d : q11EdgeS005G026082F03AtanSeries.lo = N3.frac (-1039757691000177538160952170913164186185511727880774557481039957224521082924146352087503642731583763050971766050202949601487142118545161336760126805791) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d9ab0abd19bf7869 : q11EdgeS005G026082F03AtanSeries.hi = N3.frac (-1039757690982268155942091484595867522687290047283975535919682560363846970854835190917570109026083029669461491979905286083195131287652942536034841389281) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F03AtanSeries_exact : atser q11EdgeS005G026082F03AtanRatio = q11EdgeS005G026082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G026082F03AtanRatio q11EdgeS005G026082F03AtanDown q11EdgeS005G026082F03AtanUp q11EdgeS005G026082F03AtanH0 q11EdgeS005G026082F03AtanP6 q11EdgeS005G026082F03AtanSeries
    q11EdgeS005G026082F03AtanDown_exact q11EdgeS005G026082F03AtanUp_exact q11EdgeS005G026082F03AtanH0_exact q11EdgeS005G026082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F03AtanDown = N3.frac (-14527713603) (274877906944) := by simp only [q11EdgeS005G026082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082F03AtanUp = N3.frac (-58110854411) (1099511627776) := by simp only [q11EdgeS005G026082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082F03AtanH0 = N3.frac (947229470240264614559706924810969430729869167745745674888821645964493971736362698708129801739885850669478023233107557) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6ee8cec0adbd7c56
  have hBridge7 : q11EdgeS005G026082F03AtanP6 = N3.frac (88382694123801222845398855553562524009812461551895643233829849111546227967691688644582482240675550293978809065378494361841) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_73aed0f650786588
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-14527713603 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-14527713603 : Int) * (947229470240264614559706924810969430729869167745745674888821645964493971736362698708129801739885850669478023233107557 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-13761078459971975919258606147269618802431486526670158286460749738719229128205853907763887847426232740438202535033166695790997871 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanH0) = N3.frac (-13761078459971975919258606147269618802431486526670158286460749738719229128205853907763887847426232740438202535033166695790997871) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G026082F03AtanDown) = N3.frac (14527713603) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-14527713603) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (14527713603 : Int) * (88382694123801222845398855553562524009812461551895643233829849111546227967691688644582482240675550293978809065378494361841 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1283998467692135191199135319786122375168366603166388826644544808725247600409573589631941559503368111915346593452838868884176299823123 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G026082F03AtanDown) * q11EdgeS005G026082F03AtanP6) = N3.frac (1283998467692135191199135319786122375168366603166388826644544808725247600409573589631941559503368111915346593452838868884176299823123) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1283998467692135191199135319786122375168366603166388826644544808725247600409573589631941559503368111915346593452838868884176299823123 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (98769112899395014707625793829701721166797431012799140511118831440403661569967199202457043038720623993488199496372220683398176909471 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G026082F03AtanDown) * q11EdgeS005G026082F03AtanP6) / (13 : Rat)) = N3.frac (98769112899395014707625793829701721166797431012799140511118831440403661569967199202457043038720623993488199496372220683398176909471) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-13761078459971975919258606147269618802431486526670158286460749738719229128205853907763887847426232740438202535033166695790997871 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (98769112899395014707625793829701721166797431012799140511118831440403661569967199202457043038720623993488199496372220683398176909471 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-1039757691000177538160952170913164186185511727880774557481039957224521082924146352087503642731583763050971766050202949601487142118545161336760126805791 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanH0) - (((-q11EdgeS005G026082F03AtanDown) * q11EdgeS005G026082F03AtanP6) / (13 : Rat))) = N3.frac (-1039757691000177538160952170913164186185511727880774557481039957224521082924146352087503642731583763050971766050202949601487142118545161336760126805791) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-13761078459971975919258606147269618802431486526670158286460749738719229128205853907763887847426232740438202535033166695790997871 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (98769112899395014707625793829701721166797431012799140511118831440403661569967199202457043038720623993488199496372220683398176909471 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-1039757691000177462108735238379002861313650479010449259047018077369182889362646142976684233856840377159048626235322474615573529911935235120163906513121 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanH0) + (((-q11EdgeS005G026082F03AtanDown) * q11EdgeS005G026082F03AtanP6) / (13 : Rat))) = N3.frac (-1039757691000177462108735238379002861313650479010449259047018077369182889362646142976684233856840377159048626235322474615573529911935235120163906513121) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-58110854411 : Int) * 274877906944 - (-14527713603 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G026082F03AtanUp - q11EdgeS005G026082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-1039757691000177462108735238379002861313650479010449259047018077369182889362646142976684233856840377159048626235322474615573529911935235120163906513121 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 494 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-1039757690982268155942091484595867522687290047283975535919682560363846970854835190917570109026083029669461491979905286083195131287652942536034841389281 : Int) * ((385 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanH0) + (((-q11EdgeS005G026082F03AtanDown) * q11EdgeS005G026082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G026082F03AtanUp - q11EdgeS005G026082F03AtanDown)) = N3.frac (-1039757690982268155942091484595867522687290047283975535919682560363846970854835190917570109026083029669461491979905286083195131287652942536034841389281) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G026082F03AtanSeries.lo = N3.frac (-1039757691000177538160952170913164186185511727880774557481039957224521082924146352087503642731583763050971766050202949601487142118545161336760126805791) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2b89e16707dffb4d
  have hBridge53 : q11EdgeS005G026082F03AtanSeries.hi = N3.frac (-1039757690982268155942091484595867522687290047283975535919682560363846970854835190917570109026083029669461491979905286083195131287652942536034841389281) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d9ab0abd19bf7869
  have hInt54 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-1039757691000177538160952170913164186185511727880774557481039957224521082924146352087503642731583763050971766050202949601487142118545161336760126805791 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (-1039757691000177538160952170913164186185511727880774557481039957224521082924146352087503642731583763050971766050202949601487142118545161336760126805791 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanH0) - (((-q11EdgeS005G026082F03AtanDown) * q11EdgeS005G026082F03AtanP6) / (13 : Rat))) = q11EdgeS005G026082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-1039757690982268155942091484595867522687290047283975535919682560363846970854835190917570109026083029669461491979905286083195131287652942536034841389281 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (-1039757690982268155942091484595867522687290047283975535919682560363846970854835190917570109026083029669461491979905286083195131287652942536034841389281 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G026082F03AtanDown * q11EdgeS005G026082F03AtanH0) + (((-q11EdgeS005G026082F03AtanDown) * q11EdgeS005G026082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G026082F03AtanUp - q11EdgeS005G026082F03AtanDown)) = q11EdgeS005G026082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_6e11d6477dc9cefb : q11EdgeS005G026082F03AtanShifted.lo = N3.frac (360892991656875894951362432059555833651295972761180986167786421335697420381095903757532605808437878227449324624818781355370680672426370571373758393850335398418688273) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0dc5f5025715fcde : q11EdgeS005G026082F03AtanShifted.hi = N3.frac (360892991658583866739601307169089822639392006728843423021334840475285751157098979399387859356439594280453552965787266034498718721103998698000243315718438772439537391) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F03AtanShifted_exact : atanS q11EdgeS005G026082F03AtanReduced = q11EdgeS005G026082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G026082F03AtanReduced q11EdgeS005G026082F03AtanRatio q11EdgeS005G026082F03AtanIndex q11EdgeS005G026082F03AtanSeries q11EdgeS005G026082F03AtanShifted
    q11EdgeS005G026082F03AtanIndex_exact q11EdgeS005G026082F03AtanRatio_exact q11EdgeS005G026082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082F03AtanSeries.lo = N3.frac (-1039757691000177538160952170913164186185511727880774557481039957224521082924146352087503642731583763050971766050202949601487142118545161336760126805791) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2b89e16707dffb4d
  have hBridge9 : q11EdgeS005G026082F03AtanSeries.hi = N3.frac (-1039757690982268155942091484595867522687290047283975535919682560363846970854835190917570109026083029669461491979905286083195131287652942536034841389281) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d9ab0abd19bf7869
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (-1039757691000177538160952170913164186185511727880774557481039957224521082924146352087503642731583763050971766050202949601487142118545161336760126805791 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (360892991656875894951362432059555833651295972761180986167786421335697420381095903757532605808437878227449324624818781355370680672426370571373758393850335398418688273 : Int) * 1000000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G026082F03AtanSeries.lo) = N3.frac (360892991656875894951362432059555833651295972761180986167786421335697420381095903757532605808437878227449324624818781355370680672426370571373758393850335398418688273) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (-1039757690982268155942091484595867522687290047283975535919682560363846970854835190917570109026083029669461491979905286083195131287652942536034841389281 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (360892991658583866739601307169089822639392006728843423021334840475285751157098979399387859356439594280453552965787266034498718721103998698000243315718438772439537391 : Int) * 1000000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G026082F03AtanSeries.hi) = N3.frac (360892991658583866739601307169089822639392006728843423021334840475285751157098979399387859356439594280453552965787266034498718721103998698000243315718438772439537391) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G026082F03AtanShifted.lo = N3.frac (360892991656875894951362432059555833651295972761180986167786421335697420381095903757532605808437878227449324624818781355370680672426370571373758393850335398418688273) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6e11d6477dc9cefb
  have hBridge21 : q11EdgeS005G026082F03AtanShifted.hi = N3.frac (360892991658583866739601307169089822639392006728843423021334840475285751157098979399387859356439594280453552965787266034498718721103998698000243315718438772439537391) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0dc5f5025715fcde
  have hInt22 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (360892991656875894951362432059555833651295972761180986167786421335697420381095903757532605808437878227449324624818781355370680672426370571373758393850335398418688273 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (360892991656875894951362432059555833651295972761180986167786421335697420381095903757532605808437878227449324624818781355370680672426370571373758393850335398418688273 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G026082F03AtanSeries.lo) = q11EdgeS005G026082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (360892991658583866739601307169089822639392006728843423021334840475285751157098979399387859356439594280453552965787266034498718721103998698000243315718438772439537391 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (360892991658583866739601307169089822639392006728843423021334840475285751157098979399387859356439594280453552965787266034498718721103998698000243315718438772439537391 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G026082F03AtanSeries.hi) = q11EdgeS005G026082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G026082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_56dbae9d601c0b69 : q11EdgeS005G026082F03AtanPositive.lo = N3.frac (2588947625630879930697851635201437810713966756922607887250528190946763967146548537307759167788120770230655867665625130846081755378913662948785626748632720529073350929) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_efb4a210776ecc73 : q11EdgeS005G026082F03AtanPositive.hi = N3.frac (2588947625632587902495480144622469120085515251308007582133086065437336781462245170992237609769291312562928204207214274969713960368854896933339826284848683198742025967) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G026082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F03AtanPositive_exact : atanP q11EdgeS005G026082F03AtanMagnitude = q11EdgeS005G026082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082F03AtanMagnitude q11EdgeS005G026082F03AtanReduced q11EdgeS005G026082F03AtanShifted q11EdgeS005G026082F03AtanPositive
    q11EdgeS005G026082F03AtanReduced_exact q11EdgeS005G026082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F03AtanMagnitude = N3.frac (42762764663703251216589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8320674243725000000000 < (42762764663703251216589 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G026082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G026082F03AtanShifted.lo = N3.frac (360892991656875894951362432059555833651295972761180986167786421335697420381095903757532605808437878227449324624818781355370680672426370571373758393850335398418688273) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6e11d6477dc9cefb
  have hBridge24 : q11EdgeS005G026082F03AtanShifted.hi = N3.frac (360892991658583866739601307169089822639392006728843423021334840475285751157098979399387859356439594280453552965787266034498718721103998698000243315718438772439537391) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0dc5f5025715fcde
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) - (360892991658583866739601307169089822639392006728843423021334840475285751157098979399387859356439594280453552965787266034498718721103998698000243315718438772439537391 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (2588947625630879930697851635201437810713966756922607887250528190946763967146548537307759167788120770230655867665625130846081755378913662948785626748632720529073350929 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082F03AtanShifted.hi) = N3.frac (2588947625630879930697851635201437810713966756922607887250528190946763967146548537307759167788120770230655867665625130846081755378913662948785626748632720529073350929) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) - (360892991656875894951362432059555833651295972761180986167786421335697420381095903757532605808437878227449324624818781355370680672426370571373758393850335398418688273 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (2588947625632587902495480144622469120085515251308007582133086065437336781462245170992237609769291312562928204207214274969713960368854896933339826284848683198742025967 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082F03AtanShifted.lo) = N3.frac (2588947625632587902495480144622469120085515251308007582133086065437336781462245170992237609769291312562928204207214274969713960368854896933339826284848683198742025967) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G026082F03AtanPositive.lo = N3.frac (2588947625630879930697851635201437810713966756922607887250528190946763967146548537307759167788120770230655867665625130846081755378913662948785626748632720529073350929) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_56dbae9d601c0b69
  have hBridge46 : q11EdgeS005G026082F03AtanPositive.hi = N3.frac (2588947625632587902495480144622469120085515251308007582133086065437336781462245170992237609769291312562928204207214274969713960368854896933339826284848683198742025967) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_efb4a210776ecc73
  have hInt47 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (2588947625630879930697851635201437810713966756922607887250528190946763967146548537307759167788120770230655867665625130846081755378913662948785626748632720529073350929 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (2588947625630879930697851635201437810713966756922607887250528190946763967146548537307759167788120770230655867665625130846081755378913662948785626748632720529073350929 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082F03AtanShifted.hi) = q11EdgeS005G026082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (2588947625632587902495480144622469120085515251308007582133086065437336781462245170992237609769291312562928204207214274969713960368854896933339826284848683198742025967 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (2588947625632587902495480144622469120085515251308007582133086065437336781462245170992237609769291312562928204207214274969713960368854896933339826284848683198742025967 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082F03AtanShifted.lo) = q11EdgeS005G026082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G026082F03AtanValue_exact : atanI q11EdgeS005G026082F03AtanArgument = q11EdgeS005G026082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G026082F03AtanArgument q11EdgeS005G026082F03AtanMagnitude q11EdgeS005G026082F03AtanPositive q11EdgeS005G026082F03AtanValue
    q11EdgeS005G026082F03AtanMagnitude_exact q11EdgeS005G026082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F03AtanArgument = N3.frac (42762764663703251216589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8320674243725000000000 ≤ (42762764663703251216589 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G026082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082F03AtanPositive.lo = N3.frac (2588947625630879930697851635201437810713966756922607887250528190946763967146548537307759167788120770230655867665625130846081755378913662948785626748632720529073350929) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_56dbae9d601c0b69
  have hBridge10 : q11EdgeS005G026082F03AtanPositive.hi = N3.frac (2588947625632587902495480144622469120085515251308007582133086065437336781462245170992237609769291312562928204207214274969713960368854896933339826284848683198742025967) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_efb4a210776ecc73
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1515808775746 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) ≤ (2588947625630879930697851635201437810713966756922607887250528190946763967146548537307759167788120770230655867665625130846081755378913662948785626748632720529073350929 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1541287012683862526108861625001067915120568536808365825363527022423667853617468752850823566572572186638755743011719340584580193026529836516301667296732012847671803904 rfl
  have hInt13 : (2588947625630879930697851635201437810713966756922607887250528190946763967146548537307759167788120770230655867665625130846081755378913662948785626748632720529073350929 : Int) * 1099511627776 < ((1515808775746 : Int)+1) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 336639849615601550581630458546383690681322533388530882575184586100969833016296503002798073551559702262077645241001831000962729843042022613263516703267987152328196095 rfl
  have hBridge14 : (rdn q11EdgeS005G026082F03AtanPositive.lo) = N3.frac (1515808775746) 1099511627776 := root129_rdn_cert (1515808775746 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1515808775748 : Int)-1) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) < (2588947625632587902495480144622469120085515251308007582133086065437336781462245170992237609769291312562928204207214274969713960368854896933339826284848683198742025967 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1541295001790421699481055837225544952731492675306414849081237248804031416808187625294399268065912505515488531944508867025433155096236351148253861698987486476230459391 rfl
  have hInt17 : (2588947625632587902495480144622469120085515251308007582133086065437336781462245170992237609769291312562928204207214274969713960368854896933339826284848683198742025967 : Int) * 1099511627776 ≤ (1515808775748 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 336631860509042377209436246321906653070398394890481858857474359720606269825577630559222372058219383385344856308212304560109767773335507981311322301012513523769540608 rfl
  have hBridge18 : (rup q11EdgeS005G026082F03AtanPositive.hi) = N3.frac (1515808775748) 1099511627776 := root129_rup_cert (1515808775748 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G026082F03AtanValue.lo = N3.frac (757904387873) (549755813888) := by simp only [q11EdgeS005G026082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G026082F03AtanValue.hi = N3.frac (378952193937) (274877906944) := by simp only [q11EdgeS005G026082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1515808775746 : Int) * 549755813888 = (757904387873 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G026082F03AtanPositive.lo) = q11EdgeS005G026082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1515808775748 : Int) * 274877906944 = (378952193937 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G026082F03AtanPositive.hi) = q11EdgeS005G026082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G026082F03 : EV := ⟨⟨((2282496970093 : Rat) / 1099511627776), ((2282496970099 : Rat) / 1099511627776)⟩, ⟨((2870062303189 : Rat) / 2199023255552), ((2870062303191 : Rat) / 2199023255552)⟩, ⟨((757904387873 : Rat) / 549755813888), ((378952193937 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G026082F03AtU_exact : edge q11EdgeS005G026082F03U q11EdgeS005G026082Y = q11EdgeS005G026082F03 := by
  refine q11Edge082_exact q11EdgeS005G026082F03U q11EdgeS005G026082Y q11EdgeS005G026082F03LogArgument q11EdgeS005G026082F03AtanArgument q11EdgeS005G026082F03LogValue q11EdgeS005G026082F03AtanValue q11EdgeS005G026082F03
    q11EdgeS005G026082F03LogArgument_exact q11EdgeS005G026082F03AtanArgument_exact q11EdgeS005G026082F03LogValue_exact q11EdgeS005G026082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F03U = N3.frac (42762764663703251216589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 11811754332707400805000 ≤ (42762764663703251216589 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G026082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2362350866541480161 ≤ (1664134848745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G026082F03LogValue.lo = N3.frac (2870062303189) (1099511627776) := by simp only [q11EdgeS005G026082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G026082F03LogValue.hi = N3.frac (2870062303191) (1099511627776) := by simp only [q11EdgeS005G026082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2870062303189 : Int) * (2199023255552 : Int) = (2870062303189 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F03LogValue.lo) = N3.frac (2870062303189) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2870062303191 : Int) * (2199023255552 : Int) = (2870062303191 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F03LogValue.hi) = N3.frac (2870062303191) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G026082F03AtanValue.lo = N3.frac (757904387873) (549755813888) := by simp only [q11EdgeS005G026082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G026082F03AtanValue.hi = N3.frac (378952193937) (274877906944) := by simp only [q11EdgeS005G026082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2870062303189 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (671039047637 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F03LogValue.lo) - (1 : Rat)) = N3.frac (671039047637) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (42762764663703251216589 : Int) * (671039047637 : Int) * (25974322466490669872455205519360000 : Int) = (28695484874256586277960444175650193 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F03LogValue.lo) - (1 : Rat))) = N3.frac (28695484874256586277960444175650193) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (20292439426945835837855629312 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1664134848745000000 : Int) * (757904387873 : Int) * (20292439426945835837855629312 : Int) = (19707110998065729176084140625 : Int) * 2362350866541480161 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G026082Y * q11EdgeS005G026082F03AtanValue.lo) = N3.frac (19707110998065729176084140625) (20292439426945835837855629312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (20292439426945835837855629312 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((28695484874256586277960444175650193 : Int) * 20292439426945835837855629312 + (19707110998065729176084140625 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (53920586951780719623348144175650193 : Int) * 25974322466490669872455205519360000 * 20292439426945835837855629312 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F03AtanValue.lo)) = N3.frac (53920586951780719623348144175650193) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2870062303191 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (671039047639 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F03LogValue.hi) - (1 : Rat)) = N3.frac (671039047639) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (42762764663703251216589 : Int) * (671039047639 : Int) * (25974322466490669872455205519360000 : Int) = (28695484874342111807287850678083371 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F03LogValue.hi) - (1 : Rat))) = N3.frac (28695484874342111807287850678083371) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (10146219713472917918927814656 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1664134848745000000 : Int) * (378952193937 : Int) * (10146219713472917918927814656 : Int) = (9853555499045865641547890625 : Int) * 2362350866541480161 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G026082Y * q11EdgeS005G026082F03AtanValue.hi) = N3.frac (9853555499045865641547890625) (10146219713472917918927814656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (10146219713472917918927814656 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((28695484874342111807287850678083371 : Int) * 10146219713472917918927814656 + (9853555499045865641547890625 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (53920586951899527849650450678083371 : Int) * 25974322466490669872455205519360000 * 10146219713472917918927814656 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F03AtanValue.hi)) = N3.frac (53920586951899527849650450678083371) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt79 : (2282496970093 : Int) * 25974322466490669872455205519360000 ≤ (53920586951780719623348144175650193 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (53920586951780719623348144175650193 : Int) * 1099511627776 < ((2282496970093 : Int)+1) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F03AtanValue.lo))) = N3.frac (2282496970093) 1099511627776 := root129_rdn_cert (2282496970093 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt83 : ((2282496970099 : Int)-1) * 25974322466490669872455205519360000 < (53920586951899527849650450678083371 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (53920586951899527849650450678083371 : Int) * 1099511627776 ≤ (2282496970099 : Int) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F03AtanValue.hi))) = N3.frac (2282496970099) 1099511627776 := root129_rup_cert (2282496970099 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G026082F03.g.lo = N3.frac (2282496970093) (1099511627776) := by simp only [q11EdgeS005G026082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2282496970093 : Int) * 1099511627776 = (2282496970093 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F03AtanValue.lo))) = q11EdgeS005G026082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G026082F03.g.hi = N3.frac (2282496970099) (1099511627776) := by simp only [q11EdgeS005G026082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2282496970099 : Int) * 1099511627776 = (2282496970099 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F03AtanValue.hi))) = q11EdgeS005G026082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G026082F03.l.lo = N3.frac (2870062303189) (2199023255552) := by simp only [q11EdgeS005G026082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2870062303189 : Int) * 2199023255552 = (2870062303189 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F03LogValue.lo) = q11EdgeS005G026082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G026082F03.l.hi = N3.frac (2870062303191) (2199023255552) := by simp only [q11EdgeS005G026082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2870062303191 : Int) * 2199023255552 = (2870062303191 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F03LogValue.hi) = q11EdgeS005G026082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G026082F03.a.lo = N3.frac (757904387873) (549755813888) := by simp only [q11EdgeS005G026082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (757904387873 : Int) * 549755813888 = (757904387873 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G026082F03AtanValue.lo = q11EdgeS005G026082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G026082F03.a.hi = N3.frac (378952193937) (274877906944) := by simp only [q11EdgeS005G026082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (378952193937 : Int) * 274877906944 = (378952193937 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G026082F03AtanValue.hi = q11EdgeS005G026082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G026082F03_exact : edge (q11EdgeS005G026082X + frequencyEdge 3) q11EdgeS005G026082Y = q11EdgeS005G026082F03 := by
  rw [q11EdgeS005G026082F03U_exact]
  exact q11EdgeS005G026082F03AtU_exact

end Li2Lean.P0.Q11Data
end
