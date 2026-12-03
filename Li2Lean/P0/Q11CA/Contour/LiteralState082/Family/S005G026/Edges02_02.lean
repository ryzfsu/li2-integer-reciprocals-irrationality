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

def q11EdgeS005G026082P02U : Rat := ((-4484252667126352003411 : Rat) / 11811754332707400805000)
def q11EdgeS005G026082P02LogArgument : Rat := ((89342141852818402207444729523039973355634921 : Rat) / 139517540416232055270338490418914648025000000)
def q11EdgeS005G026082P02AtanArgument : Rat := ((-4484252667126352003411 : Rat) / 8320674243725000000000)
theorem q11EdgeS005G026082P02U_exact : q11EdgeS005G026082X - pinnedEdge 2 = q11EdgeS005G026082P02U := by
  have hBridge1 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1421624499227348399089 : Int) * 32 - (16 : Int) * 11811754332707400805000) * (11811754332707400805000 : Int) = (-4484252667126352003411 : Int) * 11811754332707400805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082X - pinnedEdge 2) = N3.frac (-4484252667126352003411) (11811754332707400805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G026082P02U = N3.frac (-4484252667126352003411) (11811754332707400805000) := by simp only [q11EdgeS005G026082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-4484252667126352003411 : Int) * 11811754332707400805000 = (-4484252667126352003411 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G026082X - pinnedEdge 2) = q11EdgeS005G026082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G026082P02LogArgument_exact : q11EdgeS005G026082P02U ^ 2 + q11EdgeS005G026082Y ^ 2 = q11EdgeS005G026082P02LogArgument := by
  have hBridge1 : q11EdgeS005G026082P02U = N3.frac (-4484252667126352003411) (11811754332707400805000) := by simp only [q11EdgeS005G026082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-4484252667126352003411 : Int) * (-4484252667126352003411 : Int) * (139517540416232055270338490418914648025000000 : Int) = (20108521982629801505569104523039973355634921 : Int) * 11811754332707400805000 * 11811754332707400805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P02U * q11EdgeS005G026082P02U) = N3.frac (20108521982629801505569104523039973355634921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P02U ^ 2) = (q11EdgeS005G026082P02U * q11EdgeS005G026082P02U) := pow_two q11EdgeS005G026082P02U
  have hBridge8 : (q11EdgeS005G026082P02U ^ 2) = N3.frac (20108521982629801505569104523039973355634921) (139517540416232055270338490418914648025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((20108521982629801505569104523039973355634921 : Int) * 5580701616649282210813539616756585921 + (2769344794807544028075025000000000000 : Int) * 139517540416232055270338490418914648025000000) * (139517540416232055270338490418914648025000000 : Int) = (89342141852818402207444729523039973355634921 : Int) * 139517540416232055270338490418914648025000000 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G026082P02U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = N3.frac (89342141852818402207444729523039973355634921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082P02LogArgument = N3.frac (89342141852818402207444729523039973355634921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (89342141852818402207444729523039973355634921 : Int) * 139517540416232055270338490418914648025000000 = (89342141852818402207444729523039973355634921 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G026082P02U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = q11EdgeS005G026082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G026082P02AtanArgument_exact : q11EdgeS005G026082P02U / q11EdgeS005G026082Y = q11EdgeS005G026082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G026082P02U = N3.frac (-4484252667126352003411) (11811754332707400805000) := by simp only [q11EdgeS005G026082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1664134848745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-4484252667126352003411 : Int) * 2362350866541480161 * (8320674243725000000000 : Int) = (-4484252667126352003411 : Int) * 11811754332707400805000 * (1664134848745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P02U / q11EdgeS005G026082Y) = N3.frac (-4484252667126352003411) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G026082P02AtanArgument = N3.frac (-4484252667126352003411) (8320674243725000000000) := by simp only [q11EdgeS005G026082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-4484252667126352003411 : Int) * 8320674243725000000000 = (-4484252667126352003411 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P02U / q11EdgeS005G026082Y) = q11EdgeS005G026082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G026082P02LogK : Int := -1
def q11EdgeS005G026082P02LogDown : Rat := ((1408177402275 : Rat) / 1099511627776)
def q11EdgeS005G026082P02LogUp : Rat := ((352044350569 : Rat) / 274877906944)
def q11EdgeS005G026082P02LogY : Rat := ((308665774499 : Rat) / 2507689030051)
theorem q11EdgeS005G026082P02LogK_exact : logRed q11EdgeS005G026082P02LogArgument = q11EdgeS005G026082P02LogK := by
  have hBridge1 : q11EdgeS005G026082P02LogArgument = N3.frac (89342141852818402207444729523039973355634921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139517540416232055270338490418914648025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (48692175665168310158390778509169435103043481 : Int) * 89342141852818402207444729523039973355634921 + (-31180762307172177961749932830363540103846249 : Int) * 139517540416232055270338490418914648025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G026082P02LogArgument.num = (89342141852818402207444729523039973355634921 : Int) ∧ q11EdgeS005G026082P02LogArgument.den = (139517540416232055270338490418914648025000000 : Nat) := N3.canonical hInt2 (48692175665168310158390778509169435103043481) (-31180762307172177961749932830363540103846249) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 89342141852818402207444729523039973355634921 := by decide +kernel
  have hInt6 : (89342141852818402207444729523039973355634921 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 89342141852818402207444729523039973355634921 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 139517540416232055270338490418914648025000000 := by decide +kernel
  have hInt9 : (139517540416232055270338490418914648025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 139517540416232055270338490418914648025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (89342141852818402207444729523039973355634921 : Int) * 1 * (139517540416232055270338490418914648025000000 : Int) = (89342141852818402207444729523039973355634921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P02LogArgument / pow2z (0 : Int)) = N3.frac (89342141852818402207444729523039973355634921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (89342141852818402207444729523039973355634921 : Int) * 3 ≤ (4 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G026082P02LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (89342141852818402207444729523039973355634921 : Int) * 3 < (2 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G026082P02LogArgument / pow2z (0 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 146 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G026082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G026082P02LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 89342141852818402207444729523039973355634921 : Int) - (Nat.log2 139517540416232055270338490418914648025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G026082P02LogArgument 0 he hBridge42 hBridge46
theorem q11EdgeS005G026082P02LogDown_exact : rdn (q11EdgeS005G026082P02LogArgument / pow2z q11EdgeS005G026082P02LogK) = q11EdgeS005G026082P02LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G026082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G026082P02LogK]
  have hBridge9 : pow2z q11EdgeS005G026082P02LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G026082P02LogArgument = N3.frac (89342141852818402207444729523039973355634921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (69758770208116027635169245209457324012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (89342141852818402207444729523039973355634921 : Int) * 2 * (69758770208116027635169245209457324012500000 : Int) = (89342141852818402207444729523039973355634921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082P02LogArgument / pow2z q11EdgeS005G026082P02LogK) = N3.frac (89342141852818402207444729523039973355634921) (69758770208116027635169245209457324012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (69758770208116027635169245209457324012500000 : Nat) := by decide +kernel
  have hInt18 : (1408177402275 : Int) * 69758770208116027635169245209457324012500000 ≤ (89342141852818402207444729523039973355634921 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (89342141852818402207444729523039973355634921 : Int) * 1099511627776 < ((1408177402275 : Int)+1) * 69758770208116027635169245209457324012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G026082P02LogArgument / pow2z q11EdgeS005G026082P02LogK)) = N3.frac (1408177402275) 1099511627776 := root129_rdn_cert (1408177402275 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G026082P02LogDown = N3.frac (1408177402275) (1099511627776) := by simp only [q11EdgeS005G026082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1408177402275 : Int) * 1099511627776 = (1408177402275 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G026082P02LogArgument / pow2z q11EdgeS005G026082P02LogK)) = q11EdgeS005G026082P02LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G026082P02LogUp_exact : rup (q11EdgeS005G026082P02LogArgument / pow2z q11EdgeS005G026082P02LogK) = q11EdgeS005G026082P02LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G026082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G026082P02LogK]
  have hBridge16 : pow2z q11EdgeS005G026082P02LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G026082P02LogArgument = N3.frac (89342141852818402207444729523039973355634921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (69758770208116027635169245209457324012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (89342141852818402207444729523039973355634921 : Int) * 2 * (69758770208116027635169245209457324012500000 : Int) = (89342141852818402207444729523039973355634921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G026082P02LogArgument / pow2z q11EdgeS005G026082P02LogK) = N3.frac (89342141852818402207444729523039973355634921) (69758770208116027635169245209457324012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (69758770208116027635169245209457324012500000 : Nat) := by decide +kernel
  have hInt25 : ((1408177402276 : Int)-1) * 69758770208116027635169245209457324012500000 < (89342141852818402207444729523039973355634921 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (89342141852818402207444729523039973355634921 : Int) * 1099511627776 ≤ (1408177402276 : Int) * 69758770208116027635169245209457324012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G026082P02LogArgument / pow2z q11EdgeS005G026082P02LogK)) = N3.frac (1408177402276) 1099511627776 := root129_rup_cert (1408177402276 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G026082P02LogUp = N3.frac (352044350569) (274877906944) := by simp only [q11EdgeS005G026082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1408177402276 : Int) * 274877906944 = (352044350569 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G026082P02LogArgument / pow2z q11EdgeS005G026082P02LogK)) = q11EdgeS005G026082P02LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G026082P02LogY_exact : logCoordinate q11EdgeS005G026082P02LogDown = q11EdgeS005G026082P02LogY := by
  have hBridge1 : q11EdgeS005G026082P02LogDown = N3.frac (1408177402275) (1099511627776) := by simp only [q11EdgeS005G026082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1408177402275 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (308665774499 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082P02LogDown - (1 : Rat)) = N3.frac (308665774499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1408177402275 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2507689030051 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P02LogDown + (1 : Rat)) = N3.frac (2507689030051) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (308665774499 : Int) * 1099511627776 * (2507689030051 : Int) = (308665774499 : Int) * 1099511627776 * (2507689030051 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G026082P02LogDown - (1 : Rat)) / (q11EdgeS005G026082P02LogDown + (1 : Rat))) = N3.frac (308665774499) (2507689030051) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G026082P02LogDown = ((q11EdgeS005G026082P02LogDown - (1 : Rat)) / (q11EdgeS005G026082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G026082P02LogDown = N3.frac (308665774499) (2507689030051) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G026082P02LogY = N3.frac (308665774499) (2507689030051) := by simp only [q11EdgeS005G026082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (308665774499 : Int) * 2507689030051 = (308665774499 : Int) * 2507689030051 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G026082P02LogDown = q11EdgeS005G026082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G026082P02LogH0 : Rat := ((34248996215751220746601438899140203277834664335407578088859326365863857031307511931793995820771211225650480562224835481776664908 : Rat) / 34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465)
def q11EdgeS005G026082P02LogH1 : Rat := ((1822822253651001255489879552177328644151888964129615767064559371208462604822903190612273341304975573443 : Rat) / 5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465)
def q11EdgeS005G026082P02LogH2 : Rat := ((174222965592186526500007764735421301141390499375000359769403993382156881672288 : Rat) / 861678624632042829008976592233815046275191514796996498501107268620679495930465)
def q11EdgeS005G026082P02LogH3 : Rat := ((3961688532391214725518125038271050975424283668958239 : Rat) / 27404883178523613091015937079997083084571428253444293)
def q11EdgeS005G026082P02LogH4 : Rat := ((70031018028942984659997620 : Rat) / 622561922872374392925197499)
def q11EdgeS005G026082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P02LogP1 : Rat := ((95274560347067518701001 : Rat) / 6288504271438125181062601)
def q11EdgeS005G026082P02LogP2 : Rat := ((9077241849327010389515146206389678862438402001 : Rat) / 39545285971895545585881583088018878909915480885201)
def q11EdgeS005G026082P02LogP3 : Rat := ((864830226358633016271295248018764469479407867177325442621485759103001 : Rat) / 248680699749507309959300603819282841637861909032322221789641347365275467801)
def q11EdgeS005G026082P02LogP4 : Rat := ((82396319591173643586636287722838815987545255611064875963009703792867203441888602038480804001 : Rat) / 1563829642598998625429309888612199648589206013640445279289532378103970539003860003502586406540810401)
def q11EdgeS005G026082P02LogP5 : Rat := ((7850273123265534966916907809189659820709503817285520812523397370667480766607793898912398491594139612848621603505001 : Rat) / 9834149387285359541650093325761659263461731179460118986727853647868833056074912263133509960523840485902820223460668852913001)
def q11EdgeS005G026082P02LogP6 : Rat := ((747931320423524421154549533673435378881768980397931602638003265356307353812022889504142237655194525028734923663268900470717390336127206001 : Rat) / 61842090427904605054338279100229763576008867187039329013332575926193147106815261375827194132963046554126831590917644479132246016299703271239387775601)
theorem q11EdgeS005G026082P02LogH6_exact : hsum (q11EdgeS005G026082P02LogY ^ 2) 6 0 = q11EdgeS005G026082P02LogH6 := by
  have hBridge1 : q11EdgeS005G026082P02LogY = N3.frac (308665774499) (2507689030051) := by simp only [q11EdgeS005G026082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (308665774499 : Int) * (308665774499 : Int) * (6288504271438125181062601 : Int) = (95274560347067518701001 : Int) * 2507689030051 * 2507689030051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) = N3.frac (95274560347067518701001) (6288504271438125181062601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P02LogY ^ 2) = (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) := pow_two q11EdgeS005G026082P02LogY
  have hBridge8 : (q11EdgeS005G026082P02LogY ^ 2) = N3.frac (95274560347067518701001) (6288504271438125181062601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G026082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G026082P02LogH5_exact : hsum (q11EdgeS005G026082P02LogY ^ 2) 5 1 = q11EdgeS005G026082P02LogH5 := by
  have hBridge1 : q11EdgeS005G026082P02LogY = N3.frac (308665774499) (2507689030051) := by simp only [q11EdgeS005G026082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (308665774499 : Int) * (308665774499 : Int) * (6288504271438125181062601 : Int) = (95274560347067518701001 : Int) * 2507689030051 * 2507689030051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) = N3.frac (95274560347067518701001) (6288504271438125181062601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P02LogY ^ 2) = (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) := pow_two q11EdgeS005G026082P02LogY
  have hBridge8 : (q11EdgeS005G026082P02LogY ^ 2) = N3.frac (95274560347067518701001) (6288504271438125181062601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95274560347067518701001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6288504271438125181062601 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH6)) = q11EdgeS005G026082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P02LogY ^ 2) 5 0 q11EdgeS005G026082P02LogH6 q11EdgeS005G026082P02LogH5 q11EdgeS005G026082P02LogH6_exact hBridge32
theorem q11EdgeS005G026082P02LogH4_exact : hsum (q11EdgeS005G026082P02LogY ^ 2) 4 2 = q11EdgeS005G026082P02LogH4 := by
  have hBridge1 : q11EdgeS005G026082P02LogY = N3.frac (308665774499) (2507689030051) := by simp only [q11EdgeS005G026082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (308665774499 : Int) * (308665774499 : Int) * (6288504271438125181062601 : Int) = (95274560347067518701001 : Int) * 2507689030051 * 2507689030051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) = N3.frac (95274560347067518701001) (6288504271438125181062601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P02LogY ^ 2) = (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) := pow_two q11EdgeS005G026082P02LogY
  have hBridge8 : (q11EdgeS005G026082P02LogY ^ 2) = N3.frac (95274560347067518701001) (6288504271438125181062601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P02LogH4 = N3.frac (70031018028942984659997620) (622561922872374392925197499) := by simp only [q11EdgeS005G026082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (69173546985819376991688611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95274560347067518701001 : Int) * (1 : Int) * (69173546985819376991688611 : Int) = (95274560347067518701001 : Int) * 6288504271438125181062601 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH5) = N3.frac (95274560347067518701001) (69173546985819376991688611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (69173546985819376991688611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (622561922872374392925197499 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 69173546985819376991688611 + (95274560347067518701001 : Int) * 9) * (622561922872374392925197499 : Int) = (70031018028942984659997620 : Int) * 9 * 69173546985819376991688611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH5)) = N3.frac (70031018028942984659997620) (622561922872374392925197499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (622561922872374392925197499 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (622561922872374392925197499 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (70031018028942984659997620 : Int) * 622561922872374392925197499 = (70031018028942984659997620 : Int) * 622561922872374392925197499 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH5)) = q11EdgeS005G026082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P02LogY ^ 2) 4 1 q11EdgeS005G026082P02LogH5 q11EdgeS005G026082P02LogH4 q11EdgeS005G026082P02LogH5_exact hBridge32
theorem q11EdgeS005G026082P02LogH3_exact : hsum (q11EdgeS005G026082P02LogY ^ 2) 3 3 = q11EdgeS005G026082P02LogH3 := by
  have hBridge1 : q11EdgeS005G026082P02LogY = N3.frac (308665774499) (2507689030051) := by simp only [q11EdgeS005G026082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (308665774499 : Int) * (308665774499 : Int) * (6288504271438125181062601 : Int) = (95274560347067518701001 : Int) * 2507689030051 * 2507689030051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) = N3.frac (95274560347067518701001) (6288504271438125181062601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P02LogY ^ 2) = (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) := pow_two q11EdgeS005G026082P02LogY
  have hBridge8 : (q11EdgeS005G026082P02LogY ^ 2) = N3.frac (95274560347067518701001) (6288504271438125181062601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P02LogH3 = N3.frac (3961688532391214725518125038271050975424283668958239) (27404883178523613091015937079997083084571428253444293) := by simp only [q11EdgeS005G026082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P02LogH4 = N3.frac (70031018028942984659997620) (622561922872374392925197499) := by simp only [q11EdgeS005G026082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (622561922872374392925197499 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3914983311217659013002276725713869012081632607634899 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95274560347067518701001 : Int) * (70031018028942984659997620 : Int) * (3914983311217659013002276725713869012081632607634899 : Int) = (6672174453365101787978330365311709048950151617620 : Int) * 6288504271438125181062601 * 622561922872374392925197499 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH4) = N3.frac (6672174453365101787978330365311709048950151617620) (3914983311217659013002276725713869012081632607634899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3914983311217659013002276725713869012081632607634899 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27404883178523613091015937079997083084571428253444293 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3914983311217659013002276725713869012081632607634899 + (6672174453365101787978330365311709048950151617620 : Int) * 7) * (27404883178523613091015937079997083084571428253444293 : Int) = (3961688532391214725518125038271050975424283668958239 : Int) * 7 * 3914983311217659013002276725713869012081632607634899 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH4)) = N3.frac (3961688532391214725518125038271050975424283668958239) (27404883178523613091015937079997083084571428253444293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27404883178523613091015937079997083084571428253444293 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27404883178523613091015937079997083084571428253444293 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3961688532391214725518125038271050975424283668958239 : Int) * 27404883178523613091015937079997083084571428253444293 = (3961688532391214725518125038271050975424283668958239 : Int) * 27404883178523613091015937079997083084571428253444293 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH4)) = q11EdgeS005G026082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P02LogY ^ 2) 3 2 q11EdgeS005G026082P02LogH4 q11EdgeS005G026082P02LogH3 q11EdgeS005G026082P02LogH4_exact hBridge32
theorem q11EdgeS005G026082P02LogH2_exact : hsum (q11EdgeS005G026082P02LogY ^ 2) 2 4 = q11EdgeS005G026082P02LogH2 := by
  have hBridge1 : q11EdgeS005G026082P02LogY = N3.frac (308665774499) (2507689030051) := by simp only [q11EdgeS005G026082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (308665774499 : Int) * (308665774499 : Int) * (6288504271438125181062601 : Int) = (95274560347067518701001 : Int) * 2507689030051 * 2507689030051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) = N3.frac (95274560347067518701001) (6288504271438125181062601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P02LogY ^ 2) = (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) := pow_two q11EdgeS005G026082P02LogY
  have hBridge8 : (q11EdgeS005G026082P02LogY ^ 2) = N3.frac (95274560347067518701001) (6288504271438125181062601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P02LogH2 = N3.frac (174222965592186526500007764735421301141390499375000359769403993382156881672288) (861678624632042829008976592233815046275191514796996498501107268620679495930465) := by simp only [q11EdgeS005G026082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P02LogH3 = N3.frac (3961688532391214725518125038271050975424283668958239) (27404883178523613091015937079997083084571428253444293) := by simp only [q11EdgeS005G026082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27404883178523613091015937079997083084571428253444293 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (172335724926408565801795318446763009255038302959399299700221453724135899186093 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95274560347067518701001 : Int) * (3961688532391214725518125038271050975424283668958239 : Int) * (172335724926408565801795318446763009255038302959399299700221453724135899186093 : Int) = (377448133155592139642489257731658377270439283120212013836507931604196497239 : Int) * 6288504271438125181062601 * 27404883178523613091015937079997083084571428253444293 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH3) = N3.frac (377448133155592139642489257731658377270439283120212013836507931604196497239) (172335724926408565801795318446763009255038302959399299700221453724135899186093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (172335724926408565801795318446763009255038302959399299700221453724135899186093 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (861678624632042829008976592233815046275191514796996498501107268620679495930465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 172335724926408565801795318446763009255038302959399299700221453724135899186093 + (377448133155592139642489257731658377270439283120212013836507931604196497239 : Int) * 5) * (861678624632042829008976592233815046275191514796996498501107268620679495930465 : Int) = (174222965592186526500007764735421301141390499375000359769403993382156881672288 : Int) * 5 * 172335724926408565801795318446763009255038302959399299700221453724135899186093 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH3)) = N3.frac (174222965592186526500007764735421301141390499375000359769403993382156881672288) (861678624632042829008976592233815046275191514796996498501107268620679495930465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (861678624632042829008976592233815046275191514796996498501107268620679495930465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (861678624632042829008976592233815046275191514796996498501107268620679495930465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (174222965592186526500007764735421301141390499375000359769403993382156881672288 : Int) * 861678624632042829008976592233815046275191514796996498501107268620679495930465 = (174222965592186526500007764735421301141390499375000359769403993382156881672288 : Int) * 861678624632042829008976592233815046275191514796996498501107268620679495930465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH3)) = q11EdgeS005G026082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P02LogY ^ 2) 2 3 q11EdgeS005G026082P02LogH3 q11EdgeS005G026082P02LogH2 q11EdgeS005G026082P02LogH3_exact hBridge32
theorem q11EdgeS005G026082P02LogH1_exact : hsum (q11EdgeS005G026082P02LogY ^ 2) 1 5 = q11EdgeS005G026082P02LogH1 := by
  have hBridge1 : q11EdgeS005G026082P02LogY = N3.frac (308665774499) (2507689030051) := by simp only [q11EdgeS005G026082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (308665774499 : Int) * (308665774499 : Int) * (6288504271438125181062601 : Int) = (95274560347067518701001 : Int) * 2507689030051 * 2507689030051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) = N3.frac (95274560347067518701001) (6288504271438125181062601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P02LogY ^ 2) = (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) := pow_two q11EdgeS005G026082P02LogY
  have hBridge8 : (q11EdgeS005G026082P02LogY ^ 2) = N3.frac (95274560347067518701001) (6288504271438125181062601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P02LogH1 = N3.frac (1822822253651001255489879552177328644151888964129615767064559371208462604822903190612273341304975573443) (5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465) := by simp only [q11EdgeS005G026082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P02LogH2 = N3.frac (174222965592186526500007764735421301141390499375000359769403993382156881672288) (861678624632042829008976592233815046275191514796996498501107268620679495930465) := by simp only [q11EdgeS005G026082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (861678624632042829008976592233815046275191514796996498501107268620679495930465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95274560347067518701001 : Int) * (174222965592186526500007764735421301141390499375000359769403993382156881672288 : Int) * (5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465 : Int) = (16599016449157843119026630830238050031356018374901469485149474498376632273444886566786041750339560288 : Int) * 6288504271438125181062601 * 861678624632042829008976592233815046275191514796996498501107268620679495930465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH2) = N3.frac (16599016449157843119026630830238050031356018374901469485149474498376632273444886566786041750339560288) (5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465 + (16599016449157843119026630830238050031356018374901469485149474498376632273444886566786041750339560288 : Int) * 3) * (5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465 : Int) = (1822822253651001255489879552177328644151888964129615767064559371208462604822903190612273341304975573443 : Int) * 3 * 5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH2)) = N3.frac (1822822253651001255489879552177328644151888964129615767064559371208462604822903190612273341304975573443) (5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1822822253651001255489879552177328644151888964129615767064559371208462604822903190612273341304975573443 : Int) * 5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465 = (1822822253651001255489879552177328644151888964129615767064559371208462604822903190612273341304975573443 : Int) * 5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH2)) = q11EdgeS005G026082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P02LogY ^ 2) 1 4 q11EdgeS005G026082P02LogH2 q11EdgeS005G026082P02LogH1 q11EdgeS005G026082P02LogH2_exact hBridge32
theorem q11EdgeS005G026082P02LogH0_exact : hsum (q11EdgeS005G026082P02LogY ^ 2) 0 6 = q11EdgeS005G026082P02LogH0 := by
  have hBridge1 : q11EdgeS005G026082P02LogY = N3.frac (308665774499) (2507689030051) := by simp only [q11EdgeS005G026082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (308665774499 : Int) * (308665774499 : Int) * (6288504271438125181062601 : Int) = (95274560347067518701001 : Int) * 2507689030051 * 2507689030051 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) = N3.frac (95274560347067518701001) (6288504271438125181062601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P02LogY ^ 2) = (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) := pow_two q11EdgeS005G026082P02LogY
  have hBridge8 : (q11EdgeS005G026082P02LogY ^ 2) = N3.frac (95274560347067518701001) (6288504271438125181062601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P02LogH0 = N3.frac (34248996215751220746601438899140203277834664335407578088859326365863857031307511931793995820771211225650480562224835481776664908) (34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465) := by simp only [q11EdgeS005G026082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P02LogH1 = N3.frac (1822822253651001255489879552177328644151888964129615767064559371208462604822903190612273341304975573443) (5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465) := by simp only [q11EdgeS005G026082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (95274560347067518701001 : Int) * (1822822253651001255489879552177328644151888964129615767064559371208462604822903190612273341304975573443 : Int) * (34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465 : Int) = (173668588807449934783865525376053929939765798578265799847313475998350492007940940036383807556103941997208487933617906433116443 : Int) * 6288504271438125181062601 * 5418669711605530237112558764041271782361598837264142892738229690130257917648374912136461898663908039465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH1) = N3.frac (173668588807449934783865525376053929939765798578265799847313475998350492007940940036383807556103941997208487933617906433116443) (34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465 + (173668588807449934783865525376053929939765798578265799847313475998350492007940940036383807556103941997208487933617906433116443 : Int) * 1) * (34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465 : Int) = (34248996215751220746601438899140203277834664335407578088859326365863857031307511931793995820771211225650480562224835481776664908 : Int) * 1 * 34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH1)) = N3.frac (34248996215751220746601438899140203277834664335407578088859326365863857031307511931793995820771211225650480562224835481776664908) (34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34248996215751220746601438899140203277834664335407578088859326365863857031307511931793995820771211225650480562224835481776664908 : Int) * 34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465 = (34248996215751220746601438899140203277834664335407578088859326365863857031307511931793995820771211225650480562224835481776664908 : Int) * 34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P02LogY ^ 2) * q11EdgeS005G026082P02LogH1)) = q11EdgeS005G026082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P02LogY ^ 2) 0 5 q11EdgeS005G026082P02LogH1 q11EdgeS005G026082P02LogH0 q11EdgeS005G026082P02LogH1_exact hBridge32
theorem q11EdgeS005G026082P02LogP0_exact : (q11EdgeS005G026082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P02LogP0 := by
  have hBridge1 : q11EdgeS005G026082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G026082P02LogP1_exact : (q11EdgeS005G026082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P02LogP1 := by
  have hBridge1 : q11EdgeS005G026082P02LogP1 = N3.frac (95274560347067518701001) (6288504271438125181062601) := by simp only [q11EdgeS005G026082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P02LogY = N3.frac (308665774499) (2507689030051) := by simp only [q11EdgeS005G026082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (308665774499 : Int) * (308665774499 : Int) * (6288504271438125181062601 : Int) = (95274560347067518701001 : Int) * 2507689030051 * 2507689030051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) = N3.frac (95274560347067518701001) (6288504271438125181062601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P02LogY ^ 2) = (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) := pow_two q11EdgeS005G026082P02LogY
  have hBridge10 : (q11EdgeS005G026082P02LogY ^ 2) = N3.frac (95274560347067518701001) (6288504271438125181062601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (95274560347067518701001 : Int) * (6288504271438125181062601 : Int) = (95274560347067518701001 : Int) * 1 * 6288504271438125181062601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P02LogP0 * (q11EdgeS005G026082P02LogY ^ 2)) = N3.frac (95274560347067518701001) (6288504271438125181062601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (95274560347067518701001 : Int) * 6288504271438125181062601 = (95274560347067518701001 : Int) * 6288504271438125181062601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P02LogP0 * (q11EdgeS005G026082P02LogY ^ 2)) = q11EdgeS005G026082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P02LogY ^ 2) 0 q11EdgeS005G026082P02LogP0 q11EdgeS005G026082P02LogP1 q11EdgeS005G026082P02LogP0_exact hBridge19
theorem q11EdgeS005G026082P02LogP2_exact : (q11EdgeS005G026082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P02LogP2 := by
  have hBridge1 : q11EdgeS005G026082P02LogP2 = N3.frac (9077241849327010389515146206389678862438402001) (39545285971895545585881583088018878909915480885201) := by simp only [q11EdgeS005G026082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P02LogP1 = N3.frac (95274560347067518701001) (6288504271438125181062601) := by simp only [q11EdgeS005G026082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P02LogY = N3.frac (308665774499) (2507689030051) := by simp only [q11EdgeS005G026082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (308665774499 : Int) * (308665774499 : Int) * (6288504271438125181062601 : Int) = (95274560347067518701001 : Int) * 2507689030051 * 2507689030051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) = N3.frac (95274560347067518701001) (6288504271438125181062601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P02LogY ^ 2) = (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) := pow_two q11EdgeS005G026082P02LogY
  have hBridge10 : (q11EdgeS005G026082P02LogY ^ 2) = N3.frac (95274560347067518701001) (6288504271438125181062601) := hBridge9.trans hBridge8
  have hInt11 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (39545285971895545585881583088018878909915480885201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (95274560347067518701001 : Int) * (95274560347067518701001 : Int) * (39545285971895545585881583088018878909915480885201 : Int) = (9077241849327010389515146206389678862438402001 : Int) * 6288504271438125181062601 * 6288504271438125181062601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P02LogP1 * (q11EdgeS005G026082P02LogY ^ 2)) = N3.frac (9077241849327010389515146206389678862438402001) (39545285971895545585881583088018878909915480885201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39545285971895545585881583088018878909915480885201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (39545285971895545585881583088018878909915480885201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9077241849327010389515146206389678862438402001 : Int) * 39545285971895545585881583088018878909915480885201 = (9077241849327010389515146206389678862438402001 : Int) * 39545285971895545585881583088018878909915480885201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P02LogP1 * (q11EdgeS005G026082P02LogY ^ 2)) = q11EdgeS005G026082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P02LogY ^ 2) 1 q11EdgeS005G026082P02LogP1 q11EdgeS005G026082P02LogP2 q11EdgeS005G026082P02LogP1_exact hBridge19
theorem q11EdgeS005G026082P02LogP3_exact : (q11EdgeS005G026082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P02LogP3 := by
  have hBridge1 : q11EdgeS005G026082P02LogP3 = N3.frac (864830226358633016271295248018764469479407867177325442621485759103001) (248680699749507309959300603819282841637861909032322221789641347365275467801) := by simp only [q11EdgeS005G026082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P02LogP2 = N3.frac (9077241849327010389515146206389678862438402001) (39545285971895545585881583088018878909915480885201) := by simp only [q11EdgeS005G026082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P02LogY = N3.frac (308665774499) (2507689030051) := by simp only [q11EdgeS005G026082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (308665774499 : Int) * (308665774499 : Int) * (6288504271438125181062601 : Int) = (95274560347067518701001 : Int) * 2507689030051 * 2507689030051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) = N3.frac (95274560347067518701001) (6288504271438125181062601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P02LogY ^ 2) = (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) := pow_two q11EdgeS005G026082P02LogY
  have hBridge10 : (q11EdgeS005G026082P02LogY ^ 2) = N3.frac (95274560347067518701001) (6288504271438125181062601) := hBridge9.trans hBridge8
  have hInt11 : (39545285971895545585881583088018878909915480885201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (248680699749507309959300603819282841637861909032322221789641347365275467801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9077241849327010389515146206389678862438402001 : Int) * (95274560347067518701001 : Int) * (248680699749507309959300603819282841637861909032322221789641347365275467801 : Int) = (864830226358633016271295248018764469479407867177325442621485759103001 : Int) * 39545285971895545585881583088018878909915480885201 * 6288504271438125181062601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P02LogP2 * (q11EdgeS005G026082P02LogY ^ 2)) = N3.frac (864830226358633016271295248018764469479407867177325442621485759103001) (248680699749507309959300603819282841637861909032322221789641347365275467801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (248680699749507309959300603819282841637861909032322221789641347365275467801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (248680699749507309959300603819282841637861909032322221789641347365275467801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (864830226358633016271295248018764469479407867177325442621485759103001 : Int) * 248680699749507309959300603819282841637861909032322221789641347365275467801 = (864830226358633016271295248018764469479407867177325442621485759103001 : Int) * 248680699749507309959300603819282841637861909032322221789641347365275467801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P02LogP2 * (q11EdgeS005G026082P02LogY ^ 2)) = q11EdgeS005G026082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P02LogY ^ 2) 2 q11EdgeS005G026082P02LogP2 q11EdgeS005G026082P02LogP3 q11EdgeS005G026082P02LogP2_exact hBridge19
theorem q11EdgeS005G026082P02LogP4_exact : (q11EdgeS005G026082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P02LogP4 := by
  have hBridge1 : q11EdgeS005G026082P02LogP4 = N3.frac (82396319591173643586636287722838815987545255611064875963009703792867203441888602038480804001) (1563829642598998625429309888612199648589206013640445279289532378103970539003860003502586406540810401) := by simp only [q11EdgeS005G026082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P02LogP3 = N3.frac (864830226358633016271295248018764469479407867177325442621485759103001) (248680699749507309959300603819282841637861909032322221789641347365275467801) := by simp only [q11EdgeS005G026082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P02LogY = N3.frac (308665774499) (2507689030051) := by simp only [q11EdgeS005G026082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (308665774499 : Int) * (308665774499 : Int) * (6288504271438125181062601 : Int) = (95274560347067518701001 : Int) * 2507689030051 * 2507689030051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) = N3.frac (95274560347067518701001) (6288504271438125181062601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P02LogY ^ 2) = (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) := pow_two q11EdgeS005G026082P02LogY
  have hBridge10 : (q11EdgeS005G026082P02LogY ^ 2) = N3.frac (95274560347067518701001) (6288504271438125181062601) := hBridge9.trans hBridge8
  have hInt11 : (248680699749507309959300603819282841637861909032322221789641347365275467801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1563829642598998625429309888612199648589206013640445279289532378103970539003860003502586406540810401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (864830226358633016271295248018764469479407867177325442621485759103001 : Int) * (95274560347067518701001 : Int) * (1563829642598998625429309888612199648589206013640445279289532378103970539003860003502586406540810401 : Int) = (82396319591173643586636287722838815987545255611064875963009703792867203441888602038480804001 : Int) * 248680699749507309959300603819282841637861909032322221789641347365275467801 * 6288504271438125181062601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P02LogP3 * (q11EdgeS005G026082P02LogY ^ 2)) = N3.frac (82396319591173643586636287722838815987545255611064875963009703792867203441888602038480804001) (1563829642598998625429309888612199648589206013640445279289532378103970539003860003502586406540810401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1563829642598998625429309888612199648589206013640445279289532378103970539003860003502586406540810401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1563829642598998625429309888612199648589206013640445279289532378103970539003860003502586406540810401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (82396319591173643586636287722838815987545255611064875963009703792867203441888602038480804001 : Int) * 1563829642598998625429309888612199648589206013640445279289532378103970539003860003502586406540810401 = (82396319591173643586636287722838815987545255611064875963009703792867203441888602038480804001 : Int) * 1563829642598998625429309888612199648589206013640445279289532378103970539003860003502586406540810401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P02LogP3 * (q11EdgeS005G026082P02LogY ^ 2)) = q11EdgeS005G026082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P02LogY ^ 2) 3 q11EdgeS005G026082P02LogP3 q11EdgeS005G026082P02LogP4 q11EdgeS005G026082P02LogP3_exact hBridge19
theorem q11EdgeS005G026082P02LogP5_exact : (q11EdgeS005G026082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P02LogP5 := by
  have hBridge1 : q11EdgeS005G026082P02LogP5 = N3.frac (7850273123265534966916907809189659820709503817285520812523397370667480766607793898912398491594139612848621603505001) (9834149387285359541650093325761659263461731179460118986727853647868833056074912263133509960523840485902820223460668852913001) := by simp only [q11EdgeS005G026082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P02LogP4 = N3.frac (82396319591173643586636287722838815987545255611064875963009703792867203441888602038480804001) (1563829642598998625429309888612199648589206013640445279289532378103970539003860003502586406540810401) := by simp only [q11EdgeS005G026082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P02LogY = N3.frac (308665774499) (2507689030051) := by simp only [q11EdgeS005G026082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (308665774499 : Int) * (308665774499 : Int) * (6288504271438125181062601 : Int) = (95274560347067518701001 : Int) * 2507689030051 * 2507689030051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) = N3.frac (95274560347067518701001) (6288504271438125181062601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P02LogY ^ 2) = (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) := pow_two q11EdgeS005G026082P02LogY
  have hBridge10 : (q11EdgeS005G026082P02LogY ^ 2) = N3.frac (95274560347067518701001) (6288504271438125181062601) := hBridge9.trans hBridge8
  have hInt11 : (1563829642598998625429309888612199648589206013640445279289532378103970539003860003502586406540810401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9834149387285359541650093325761659263461731179460118986727853647868833056074912263133509960523840485902820223460668852913001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (82396319591173643586636287722838815987545255611064875963009703792867203441888602038480804001 : Int) * (95274560347067518701001 : Int) * (9834149387285359541650093325761659263461731179460118986727853647868833056074912263133509960523840485902820223460668852913001 : Int) = (7850273123265534966916907809189659820709503817285520812523397370667480766607793898912398491594139612848621603505001 : Int) * 1563829642598998625429309888612199648589206013640445279289532378103970539003860003502586406540810401 * 6288504271438125181062601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P02LogP4 * (q11EdgeS005G026082P02LogY ^ 2)) = N3.frac (7850273123265534966916907809189659820709503817285520812523397370667480766607793898912398491594139612848621603505001) (9834149387285359541650093325761659263461731179460118986727853647868833056074912263133509960523840485902820223460668852913001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9834149387285359541650093325761659263461731179460118986727853647868833056074912263133509960523840485902820223460668852913001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9834149387285359541650093325761659263461731179460118986727853647868833056074912263133509960523840485902820223460668852913001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7850273123265534966916907809189659820709503817285520812523397370667480766607793898912398491594139612848621603505001 : Int) * 9834149387285359541650093325761659263461731179460118986727853647868833056074912263133509960523840485902820223460668852913001 = (7850273123265534966916907809189659820709503817285520812523397370667480766607793898912398491594139612848621603505001 : Int) * 9834149387285359541650093325761659263461731179460118986727853647868833056074912263133509960523840485902820223460668852913001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P02LogP4 * (q11EdgeS005G026082P02LogY ^ 2)) = q11EdgeS005G026082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P02LogY ^ 2) 4 q11EdgeS005G026082P02LogP4 q11EdgeS005G026082P02LogP5 q11EdgeS005G026082P02LogP4_exact hBridge19
theorem q11EdgeS005G026082P02LogP6_exact : (q11EdgeS005G026082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P02LogP6 := by
  have hBridge1 : q11EdgeS005G026082P02LogP6 = N3.frac (747931320423524421154549533673435378881768980397931602638003265356307353812022889504142237655194525028734923663268900470717390336127206001) (61842090427904605054338279100229763576008867187039329013332575926193147106815261375827194132963046554126831590917644479132246016299703271239387775601) := by simp only [q11EdgeS005G026082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P02LogP5 = N3.frac (7850273123265534966916907809189659820709503817285520812523397370667480766607793898912398491594139612848621603505001) (9834149387285359541650093325761659263461731179460118986727853647868833056074912263133509960523840485902820223460668852913001) := by simp only [q11EdgeS005G026082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P02LogY = N3.frac (308665774499) (2507689030051) := by simp only [q11EdgeS005G026082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (308665774499 : Int) * (308665774499 : Int) * (6288504271438125181062601 : Int) = (95274560347067518701001 : Int) * 2507689030051 * 2507689030051 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) = N3.frac (95274560347067518701001) (6288504271438125181062601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P02LogY ^ 2) = (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) := pow_two q11EdgeS005G026082P02LogY
  have hBridge10 : (q11EdgeS005G026082P02LogY ^ 2) = N3.frac (95274560347067518701001) (6288504271438125181062601) := hBridge9.trans hBridge8
  have hInt11 : (9834149387285359541650093325761659263461731179460118986727853647868833056074912263133509960523840485902820223460668852913001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (61842090427904605054338279100229763576008867187039329013332575926193147106815261375827194132963046554126831590917644479132246016299703271239387775601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7850273123265534966916907809189659820709503817285520812523397370667480766607793898912398491594139612848621603505001 : Int) * (95274560347067518701001 : Int) * (61842090427904605054338279100229763576008867187039329013332575926193147106815261375827194132963046554126831590917644479132246016299703271239387775601 : Int) = (747931320423524421154549533673435378881768980397931602638003265356307353812022889504142237655194525028734923663268900470717390336127206001 : Int) * 9834149387285359541650093325761659263461731179460118986727853647868833056074912263133509960523840485902820223460668852913001 * 6288504271438125181062601 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P02LogP5 * (q11EdgeS005G026082P02LogY ^ 2)) = N3.frac (747931320423524421154549533673435378881768980397931602638003265356307353812022889504142237655194525028734923663268900470717390336127206001) (61842090427904605054338279100229763576008867187039329013332575926193147106815261375827194132963046554126831590917644479132246016299703271239387775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61842090427904605054338279100229763576008867187039329013332575926193147106815261375827194132963046554126831590917644479132246016299703271239387775601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (61842090427904605054338279100229763576008867187039329013332575926193147106815261375827194132963046554126831590917644479132246016299703271239387775601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (747931320423524421154549533673435378881768980397931602638003265356307353812022889504142237655194525028734923663268900470717390336127206001 : Int) * 61842090427904605054338279100229763576008867187039329013332575926193147106815261375827194132963046554126831590917644479132246016299703271239387775601 = (747931320423524421154549533673435378881768980397931602638003265356307353812022889504142237655194525028734923663268900470717390336127206001 : Int) * 61842090427904605054338279100229763576008867187039329013332575926193147106815261375827194132963046554126831590917644479132246016299703271239387775601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P02LogP5 * (q11EdgeS005G026082P02LogY ^ 2)) = q11EdgeS005G026082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P02LogY ^ 2) 5 q11EdgeS005G026082P02LogP5 q11EdgeS005G026082P02LogP6 q11EdgeS005G026082P02LogP5_exact hBridge19
def q11EdgeS005G026082P02LogPositive : QI := ⟨((-490071069607 : Rat) / 1099511627776), ((-490071069599 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082P02LogPositive_exact : logPos q11EdgeS005G026082P02LogArgument q11EdgeS005G026082P02LogK = q11EdgeS005G026082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G026082P02LogArgument q11EdgeS005G026082P02LogK q11EdgeS005G026082P02LogDown q11EdgeS005G026082P02LogUp q11EdgeS005G026082P02LogY q11EdgeS005G026082P02LogH0 q11EdgeS005G026082P02LogP6 q11EdgeS005G026082P02LogPositive
    q11EdgeS005G026082P02LogDown_exact q11EdgeS005G026082P02LogUp_exact q11EdgeS005G026082P02LogY_exact q11EdgeS005G026082P02LogH0_exact q11EdgeS005G026082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P02LogDown = N3.frac (1408177402275) (1099511627776) := by simp only [q11EdgeS005G026082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P02LogUp = N3.frac (352044350569) (274877906944) := by simp only [q11EdgeS005G026082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P02LogY = N3.frac (308665774499) (2507689030051) := by simp only [q11EdgeS005G026082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G026082P02LogH0 = N3.frac (34248996215751220746601438899140203277834664335407578088859326365863857031307511931793995820771211225650480562224835481776664908) (34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465) := by simp only [q11EdgeS005G026082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P02LogP6 = N3.frac (747931320423524421154549533673435378881768980397931602638003265356307353812022889504142237655194525028734923663268900470717390336127206001) (61842090427904605054338279100229763576008867187039329013332575926193147106815261375827194132963046554126831590917644479132246016299703271239387775601) := by simp only [q11EdgeS005G026082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1408177402275 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G026082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2507689030051 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2507689030051 ≤ (308665774499 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G026082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (85450325285480668200603255422011143369059662270512557234977909188873941581377938893241062185115377778164379175771748214821067063296359921715 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (308665774499 : Int) * (34248996215751220746601438899140203277834664335407578088859326365863857031307511931793995820771211225650480562224835481776664908 : Int) * (85450325285480668200603255422011143369059662270512557234977909188873941581377938893241062185115377778164379175771748214821067063296359921715 : Int) = (10571492942748170654854450159870936789941135146758273199631586216178778465759940061063877382536315104447728637810673806555450074373014581092 : Int) * 2507689030051 * 34075327626943770811817573373764149347894898536829312289012012889865506539299570991757612013215107283653272074291217575343548465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogH0) = N3.frac (10571492942748170654854450159870936789941135146758273199631586216178778465759940061063877382536315104447728637810673806555450074373014581092) (85450325285480668200603255422011143369059662270512557234977909188873941581377938893241062185115377778164379175771748214821067063296359921715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (85450325285480668200603255422011143369059662270512557234977909188873941581377938893241062185115377778164379175771748214821067063296359921715 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (85450325285480668200603255422011143369059662270512557234977909188873941581377938893241062185115377778164379175771748214821067063296359921715 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (10571492942748170654854450159870936789941135146758273199631586216178778465759940061063877382536315104447728637810673806555450074373014581092 : Int) * (85450325285480668200603255422011143369059662270512557234977909188873941581377938893241062185115377778164379175771748214821067063296359921715 : Int) = (21142985885496341309708900319741873579882270293516546399263172432357556931519880122127754765072630208895457275621347613110900148746029162184 : Int) * 1 * 85450325285480668200603255422011143369059662270512557234977909188873941581377938893241062185115377778164379175771748214821067063296359921715 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogH0)) = N3.frac (21142985885496341309708900319741873579882270293516546399263172432357556931519880122127754765072630208895457275621347613110900148746029162184) (85450325285480668200603255422011143369059662270512557234977909188873941581377938893241062185115377778164379175771748214821067063296359921715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (61842090427904605054338279100229763576008867187039329013332575926193147106815261375827194132963046554126831590917644479132246016299703271239387775601 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (155080731761478330593069791266495700833162725370041935771833830171436606033172719691192140233078980139944272183462093104896797122771711632373412095623938133585651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (308665774499 : Int) * (747931320423524421154549533673435378881768980397931602638003265356307353812022889504142237655194525028734923663268900470717390336127206001 : Int) * (155080731761478330593069791266495700833162725370041935771833830171436606033172719691192140233078980139944272183462093104896797122771711632373412095623938133585651 : Int) = (230860800290586902154909691588770211764568730885721107345887589432095624559077265246711961854499539778498905442692537441894128958248801980483585568499 : Int) * 2507689030051 * 61842090427904605054338279100229763576008867187039329013332575926193147106815261375827194132963046554126831590917644479132246016299703271239387775601 := by decide +kernel
  have hBridge31 : (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogP6) = N3.frac (230860800290586902154909691588770211764568730885721107345887589432095624559077265246711961854499539778498905442692537441894128958248801980483585568499) (155080731761478330593069791266495700833162725370041935771833830171436606033172719691192140233078980139944272183462093104896797122771711632373412095623938133585651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2507689030051 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (308665774499 : Int) * (308665774499 : Int) * (6288504271438125181062601 : Int) = (95274560347067518701001 : Int) * 2507689030051 * 2507689030051 := by decide +kernel
  have hBridge36 : (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) = N3.frac (95274560347067518701001) (6288504271438125181062601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G026082P02LogY ^ 2) = (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogY) := pow_two q11EdgeS005G026082P02LogY
  have hBridge38 : (q11EdgeS005G026082P02LogY ^ 2) = N3.frac (95274560347067518701001) (6288504271438125181062601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6288504271438125181062601 - (95274560347067518701001 : Int) * 1) * (6288504271438125181062601 : Int) = (6193229711091057662361600 : Int) * 1 * 6288504271438125181062601 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G026082P02LogY ^ 2)) = N3.frac (6193229711091057662361600) (6288504271438125181062601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (155080731761478330593069791266495700833162725370041935771833830171436606033172719691192140233078980139944272183462093104896797122771711632373412095623938133585651 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6288504271438125181062601 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (152731166920760270731498753078988671150359663410994716910062815150842602991060134190298608525217547199851655336254951233031037527614394844133691911121164409241600 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6193229711091057662361600 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (230860800290586902154909691588770211764568730885721107345887589432095624559077265246711961854499539778498905442692537441894128958248801980483585568499 : Int) * 6288504271438125181062601 * (152731166920760270731498753078988671150359663410994716910062815150842602991060134190298608525217547199851655336254951233031037527614394844133691911121164409241600 : Int) = (230860800290586902154909691588770211764568730885721107345887589432095624559077265246711961854499539778498905442692537441894128958248801980483585568499 : Int) * 155080731761478330593069791266495700833162725370041935771833830171436606033172719691192140233078980139944272183462093104896797122771711632373412095623938133585651 * (6193229711091057662361600 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogP6) / ((1 : Rat) - (q11EdgeS005G026082P02LogY ^ 2))) = N3.frac (230860800290586902154909691588770211764568730885721107345887589432095624559077265246711961854499539778498905442692537441894128958248801980483585568499) (152731166920760270731498753078988671150359663410994716910062815150842602991060134190298608525217547199851655336254951233031037527614394844133691911121164409241600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (152731166920760270731498753078988671150359663410994716910062815150842602991060134190298608525217547199851655336254951233031037527614394844133691911121164409241600 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (76365583460380135365749376539494335575179831705497358455031407575421301495530067095149304262608773599925827668127475616515518763807197422066845955560582204620800 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (230860800290586902154909691588770211764568730885721107345887589432095624559077265246711961854499539778498905442692537441894128958248801980483585568499 : Int) * (76365583460380135365749376539494335575179831705497358455031407575421301495530067095149304262608773599925827668127475616515518763807197422066845955560582204620800 : Int) = (230860800290586902154909691588770211764568730885721107345887589432095624559077265246711961854499539778498905442692537441894128958248801980483585568499 : Int) * 1 * 152731166920760270731498753078988671150359663410994716910062815150842602991060134190298608525217547199851655336254951233031037527614394844133691911121164409241600 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogP6) / ((1 : Rat) - (q11EdgeS005G026082P02LogY ^ 2)))) = N3.frac (230860800290586902154909691588770211764568730885721107345887589432095624559077265246711961854499539778498905442692537441894128958248801980483585568499) (76365583460380135365749376539494335575179831705497358455031407575421301495530067095149304262608773599925827668127475616515518763807197422066845955560582204620800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G026082P02LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G026082P02LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G026082P02LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G026082P02LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((352044350569 : Int) * 1099511627776 - (1408177402275 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G026082P02LogUp - q11EdgeS005G026082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1408177402275 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1408177402275 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1408177402275 : Int) = (1 : Int) * 1099511627776 * (1408177402275 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G026082P02LogUp - q11EdgeS005G026082P02LogDown) / q11EdgeS005G026082P02LogDown) = N3.frac (1) (1408177402275) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (85450325285480668200603255422011143369059662270512557234977909188873941581377938893241062185115377778164379175771748214821067063296359921715 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (76365583460380135365749376539494335575179831705497358455031407575421301495530067095149304262608773599925827668127475616515518763807197422066845955560582204620800 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((21142985885496341309708900319741873579882270293516546399263172432357556931519880122127754765072630208895457275621347613110900148746029162184 : Int) * 76365583460380135365749376539494335575179831705497358455031407575421301495530067095149304262608773599925827668127475616515518763807197422066845955560582204620800 - (230860800290586902154909691588770211764568730885721107345887589432095624559077265246711961854499539778498905442692537441894128958248801980483585568499 : Int) * 85450325285480668200603255422011143369059662270512557234977909188873941581377938893241062185115377778164379175771748214821067063296359921715) * (2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400 : Int) = (623539849360166430976903082070670640592000554779586741807875238827871259767930412928962385130898766920828903674795731591119369126189234752337568534181460718400173 : Int) * 85450325285480668200603255422011143369059662270512557234977909188873941581377938893241062185115377778164379175771748214821067063296359921715 * 76365583460380135365749376539494335575179831705497358455031407575421301495530067095149304262608773599925827668127475616515518763807197422066845955560582204620800 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogP6) / ((1 : Rat) - (q11EdgeS005G026082P02LogY ^ 2))))) = N3.frac (623539849360166430976903082070670640592000554779586741807875238827871259767930412928962385130898766920828903674795731591119369126189234752337568534181460718400173) (2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G026082P02LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (48066411098338021603960598484102498511904419828060394840546349525240000712442249567793408215829649520827337513889440447712175735581159876407736139936432128000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((623539849360166430976903082070670640592000554779586741807875238827871259767930412928962385130898766920828903674795731591119369126189234752337568534181460718400173 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400) * (48066411098338021603960598484102498511904419828060394840546349525240000712442249567793408215829649520827337513889440447712175735581159876407736139936432128000000000000000000000 : Int) = (-21424018540636007346423500979423496368560622078800489627766281267256300150726984709084285814448621237305485592645286460022251227226339724996888420805964472239958034425781415879 : Int) * 2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogP6) / ((1 : Rat) - (q11EdgeS005G026082P02LogY ^ 2))))) + ((q11EdgeS005G026082P02LogK : Rat) * L2.hi)) = N3.frac (-21424018540636007346423500979423496368560622078800489627766281267256300150726984709084285814448621237305485592645286460022251227226339724996888420805964472239958034425781415879) (48066411098338021603960598484102498511904419828060394840546349525240000712442249567793408215829649520827337513889440447712175735581159876407736139936432128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (85450325285480668200603255422011143369059662270512557234977909188873941581377938893241062185115377778164379175771748214821067063296359921715 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (76365583460380135365749376539494335575179831705497358455031407575421301495530067095149304262608773599925827668127475616515518763807197422066845955560582204620800 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((21142985885496341309708900319741873579882270293516546399263172432357556931519880122127754765072630208895457275621347613110900148746029162184 : Int) * 76365583460380135365749376539494335575179831705497358455031407575421301495530067095149304262608773599925827668127475616515518763807197422066845955560582204620800 + (230860800290586902154909691588770211764568730885721107345887589432095624559077265246711961854499539778498905442692537441894128958248801980483585568499 : Int) * 85450325285480668200603255422011143369059662270512557234977909188873941581377938893241062185115377778164379175771748214821067063296359921715) * (2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400 : Int) = (623539849375403243796081817612894680236859388756048278046332831912699840670448724149861484637181756403225873300176659350337076597354247263581989464893377365921107 : Int) * 85450325285480668200603255422011143369059662270512557234977909188873941581377938893241062185115377778164379175771748214821067063296359921715 * 76365583460380135365749376539494335575179831705497358455031407575421301495530067095149304262608773599925827668127475616515518763807197422066845955560582204620800 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogP6) / ((1 : Rat) - (q11EdgeS005G026082P02LogY ^ 2))))) = N3.frac (623539849375403243796081817612894680236859388756048278046332831912699840670448724149861484637181756403225873300176659350337076597354247263581989464893377365921107) (2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1408177402275 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((623539849375403243796081817612894680236859388756048278046332831912699840670448724149861484637181756403225873300176659350337076597354247263581989464893377365921107 : Int) * 1408177402275 + (1 : Int) * 2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400) * (2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400 : Int) = (623539849377192836677008056496548498261130249138244958007809252367009915463889865013415960621211534311178624699400253536562853208796364093588508335785195034103123 : Int) * 2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400 * 1408177402275 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogP6) / ((1 : Rat) - (q11EdgeS005G026082P02LogY ^ 2))))) + ((q11EdgeS005G026082P02LogUp - q11EdgeS005G026082P02LogDown) / q11EdgeS005G026082P02LogDown)) = N3.frac (623539849377192836677008056496548498261130249138244958007809252367009915463889865013415960621211534311178624699400253536562853208796364093588508335785195034103123) (2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G026082P02LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (48066411098338021603960598484102498511904419828060394840546349525240000712442249567793408215829649520827337513889440447712175735581159876407736139936432128000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((623539849377192836677008056496548498261130249138244958007809252367009915463889865013415960621211534311178624699400253536562853208796364093588508335785195034103123 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400) * (48066411098338021603960598484102498511904419828060394840546349525240000712442249567793408215829649520827337513889440447712175735581159876407736139936432128000000000000000000000 : Int) = (-21424018540311254430037372769735874257503351575099059702345235048662319961880864093421854508760425825537723445404254594439956068922977144953172907179687085944045178962114515001 : Int) * 2520064254192544467069729425803313073980934446281412829016036449988902949352492214139927040666089528797552313048206695345012119205637514928205916533499212752486400 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogP6) / ((1 : Rat) - (q11EdgeS005G026082P02LogY ^ 2))))) + ((q11EdgeS005G026082P02LogUp - q11EdgeS005G026082P02LogDown) / q11EdgeS005G026082P02LogDown)) + ((q11EdgeS005G026082P02LogK : Rat) * L2.lo)) = N3.frac (-21424018540311254430037372769735874257503351575099059702345235048662319961880864093421854508760425825537723445404254594439956068922977144953172907179687085944045178962114515001) (48066411098338021603960598484102498511904419828060394840546349525240000712442249567793408215829649520827337513889440447712175735581159876407736139936432128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (48066411098338021603960598484102498511904419828060394840546349525240000712442249567793408215829649520827337513889440447712175735581159876407736139936432128000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-490071069607 : Int) * 48066411098338021603960598484102498511904419828060394840546349525240000712442249567793408215829649520827337513889440447712175735581159876407736139936432128000000000000000000000 ≤ (-21424018540636007346423500979423496368560622078800489627766281267256300150726984709084285814448621237305485592645286460022251227226339724996888420805964472239958034425781415879 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-21424018540636007346423500979423496368560622078800489627766281267256300150726984709084285814448621237305485592645286460022251227226339724996888420805964472239958034425781415879 : Int) * 1099511627776 < ((-490071069607 : Int)+1) * 48066411098338021603960598484102498511904419828060394840546349525240000712442249567793408215829649520827337513889440447712175735581159876407736139936432128000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogP6) / ((1 : Rat) - (q11EdgeS005G026082P02LogY ^ 2))))) + ((q11EdgeS005G026082P02LogK : Rat) * L2.hi))) = N3.frac (-490071069607) 1099511627776 := root129_rdn_cert (-490071069607 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (48066411098338021603960598484102498511904419828060394840546349525240000712442249567793408215829649520827337513889440447712175735581159876407736139936432128000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-490071069599 : Int)-1) * 48066411098338021603960598484102498511904419828060394840546349525240000712442249567793408215829649520827337513889440447712175735581159876407736139936432128000000000000000000000 < (-21424018540311254430037372769735874257503351575099059702345235048662319961880864093421854508760425825537723445404254594439956068922977144953172907179687085944045178962114515001 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-21424018540311254430037372769735874257503351575099059702345235048662319961880864093421854508760425825537723445404254594439956068922977144953172907179687085944045178962114515001 : Int) * 1099511627776 ≤ (-490071069599 : Int) * 48066411098338021603960598484102498511904419828060394840546349525240000712442249567793408215829649520827337513889440447712175735581159876407736139936432128000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogP6) / ((1 : Rat) - (q11EdgeS005G026082P02LogY ^ 2))))) + ((q11EdgeS005G026082P02LogUp - q11EdgeS005G026082P02LogDown) / q11EdgeS005G026082P02LogDown)) + ((q11EdgeS005G026082P02LogK : Rat) * L2.lo))) = N3.frac (-490071069599) 1099511627776 := root129_rup_cert (-490071069599 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G026082P02LogPositive.lo = N3.frac (-490071069607) (1099511627776) := by simp only [q11EdgeS005G026082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G026082P02LogPositive.hi = N3.frac (-490071069599) (1099511627776) := by simp only [q11EdgeS005G026082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-490071069607 : Int) * 1099511627776 = (-490071069607 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogP6) / ((1 : Rat) - (q11EdgeS005G026082P02LogY ^ 2))))) + ((q11EdgeS005G026082P02LogK : Rat) * L2.hi))) = q11EdgeS005G026082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-490071069599 : Int) * 1099511627776 = (-490071069599 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P02LogY * q11EdgeS005G026082P02LogP6) / ((1 : Rat) - (q11EdgeS005G026082P02LogY ^ 2))))) + ((q11EdgeS005G026082P02LogUp - q11EdgeS005G026082P02LogDown) / q11EdgeS005G026082P02LogDown)) + ((q11EdgeS005G026082P02LogK : Rat) * L2.lo))) = q11EdgeS005G026082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G026082P02LogValue : QI := ⟨((-490071069607 : Rat) / 1099511627776), ((-490071069599 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082P02LogValue_exact : logI q11EdgeS005G026082P02LogArgument = q11EdgeS005G026082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G026082P02LogArgument q11EdgeS005G026082P02LogK q11EdgeS005G026082P02LogPositive q11EdgeS005G026082P02LogValue q11EdgeS005G026082P02LogK_exact q11EdgeS005G026082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P02LogArgument = N3.frac (89342141852818402207444729523039973355634921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 139517540416232055270338490418914648025000000 < (89342141852818402207444729523039973355634921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G026082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P02LogPositive.lo = N3.frac (-490071069607) (1099511627776) := by simp only [q11EdgeS005G026082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G026082P02LogPositive.hi = N3.frac (-490071069599) (1099511627776) := by simp only [q11EdgeS005G026082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G026082P02LogValue.lo = N3.frac (-490071069607) (1099511627776) := by simp only [q11EdgeS005G026082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G026082P02LogValue.hi = N3.frac (-490071069599) (1099511627776) := by simp only [q11EdgeS005G026082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-490071069607 : Int) * 1099511627776 = (-490071069607 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082P02LogPositive.lo = q11EdgeS005G026082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-490071069599 : Int) * 1099511627776 = (-490071069599 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G026082P02LogPositive.hi = q11EdgeS005G026082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G026082P02AtanMagnitude : Rat := ((4484252667126352003411 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082P02AtanReduced : Rat := ((4484252667126352003411 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082P02AtanRatio : Rat := ((647831090527704006822 : Rat) / 21125601154576352003411)
def q11EdgeS005G026082P02AtanDown : Rat := ((16858640179 : Rat) / 549755813888)
def q11EdgeS005G026082P02AtanUp : Rat := ((33717280359 : Rat) / 1099511627776)
def q11EdgeS005G026082P02AtanIndex : Nat := 2
theorem q11EdgeS005G026082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G026082P02AtanArgument = q11EdgeS005G026082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G026082P02AtanArgument = N3.frac (-4484252667126352003411) (8320674243725000000000) := by simp only [q11EdgeS005G026082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-4484252667126352003411 : Int) * 1 < (0 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G026082P02AtanArgument) = N3.frac (4484252667126352003411) (8320674243725000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-4484252667126352003411) (8320674243725000000000))
  have hBridge8 : q11EdgeS005G026082P02AtanMagnitude = N3.frac (4484252667126352003411) (8320674243725000000000) := by simp only [q11EdgeS005G026082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4484252667126352003411 : Int) * 8320674243725000000000 = (4484252667126352003411 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G026082P02AtanArgument) = q11EdgeS005G026082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G026082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082P02AtanMagnitude = q11EdgeS005G026082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G026082P02AtanMagnitude = N3.frac (4484252667126352003411) (8320674243725000000000) := by simp only [q11EdgeS005G026082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (4484252667126352003411 : Int) * 1 ≤ (1 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G026082P02AtanReduced = N3.frac (4484252667126352003411) (8320674243725000000000) := by simp only [q11EdgeS005G026082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4484252667126352003411 : Int) * 8320674243725000000000 = (4484252667126352003411 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082P02AtanMagnitude = q11EdgeS005G026082P02AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G026082P02AtanIndex_exact : atIdx q11EdgeS005G026082P02AtanReduced = q11EdgeS005G026082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G026082P02AtanReduced = N3.frac (4484252667126352003411) (8320674243725000000000) := by simp only [q11EdgeS005G026082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 8320674243725000000000 ≤ (4484252667126352003411 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 8320674243725000000000 ≤ (4484252667126352003411 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (4484252667126352003411 : Int) * 8 < (5 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G026082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G026082P02AtanIndex]
theorem q11EdgeS005G026082P02AtanRatio_exact : (q11EdgeS005G026082P02AtanReduced - (q11EdgeS005G026082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082P02AtanReduced * ((q11EdgeS005G026082P02AtanIndex : Rat) / 4)) = q11EdgeS005G026082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G026082P02AtanReduced = N3.frac (4484252667126352003411) (8320674243725000000000) := by simp only [q11EdgeS005G026082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G026082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G026082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G026082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G026082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4484252667126352003411 : Int) * 2 - (1 : Int) * 8320674243725000000000) * (8320674243725000000000 : Int) = (323915545263852003411 : Int) * 8320674243725000000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082P02AtanReduced - ((q11EdgeS005G026082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (323915545263852003411) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16641348487450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4484252667126352003411 : Int) * (1 : Int) * (16641348487450000000000 : Int) = (4484252667126352003411 : Int) * 8320674243725000000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P02AtanReduced * ((q11EdgeS005G026082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (4484252667126352003411) (16641348487450000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (16641348487450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16641348487450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 16641348487450000000000 + (4484252667126352003411 : Int) * 1) * (16641348487450000000000 : Int) = (21125601154576352003411 : Int) * 1 * 16641348487450000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G026082P02AtanReduced * ((q11EdgeS005G026082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (21125601154576352003411) (16641348487450000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (16641348487450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (21125601154576352003411 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21125601154576352003411 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (323915545263852003411 : Int) * 16641348487450000000000 * (21125601154576352003411 : Int) = (647831090527704006822 : Int) * 8320674243725000000000 * (21125601154576352003411 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G026082P02AtanReduced - ((q11EdgeS005G026082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P02AtanReduced * ((q11EdgeS005G026082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (647831090527704006822) (21125601154576352003411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G026082P02AtanRatio = N3.frac (647831090527704006822) (21125601154576352003411) := by simp only [q11EdgeS005G026082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (21125601154576352003411 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (21125601154576352003411 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (647831090527704006822 : Int) * 21125601154576352003411 = (647831090527704006822 : Int) * 21125601154576352003411 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082P02AtanReduced - ((q11EdgeS005G026082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P02AtanReduced * ((q11EdgeS005G026082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082P02AtanDown_exact : rdn q11EdgeS005G026082P02AtanRatio = q11EdgeS005G026082P02AtanDown := by
  have hBridge1 : q11EdgeS005G026082P02AtanRatio = N3.frac (647831090527704006822) (21125601154576352003411) := by simp only [q11EdgeS005G026082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (21125601154576352003411 : Nat) := by decide +kernel
  have hInt3 : (33717280358 : Int) * 21125601154576352003411 ≤ (647831090527704006822 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (647831090527704006822 : Int) * 1099511627776 < ((33717280358 : Int)+1) * 21125601154576352003411 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G026082P02AtanRatio) = N3.frac (33717280358) 1099511627776 := root129_rdn_cert (33717280358 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P02AtanDown = N3.frac (16858640179) (549755813888) := by simp only [q11EdgeS005G026082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (33717280358 : Int) * 549755813888 = (16858640179 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G026082P02AtanRatio) = q11EdgeS005G026082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G026082P02AtanUp_exact : rup q11EdgeS005G026082P02AtanRatio = q11EdgeS005G026082P02AtanUp := by
  have hBridge1 : q11EdgeS005G026082P02AtanRatio = N3.frac (647831090527704006822) (21125601154576352003411) := by simp only [q11EdgeS005G026082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (21125601154576352003411 : Nat) := by decide +kernel
  have hInt3 : ((33717280359 : Int)-1) * 21125601154576352003411 < (647831090527704006822 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (647831090527704006822 : Int) * 1099511627776 ≤ (33717280359 : Int) * 21125601154576352003411 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G026082P02AtanRatio) = N3.frac (33717280359) 1099511627776 := root129_rup_cert (33717280359 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P02AtanUp = N3.frac (33717280359) (1099511627776) := by simp only [q11EdgeS005G026082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (33717280359 : Int) * 1099511627776 = (33717280359 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G026082P02AtanRatio) = q11EdgeS005G026082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G026082P02AtanH0 : Rat := ((8735051478326387836634259897079950418895281796795004246403746105557032589735373410178351212006066839093476172185947744557 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G026082P02AtanH1 : Rat := ((9631538934050210925403117105878361008345450573952338806683815443031837478408411774033736806384283 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G026082P02AtanH2 : Rat := ((19118799481812412826211033220293458221802984701501875711182045492540765917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G026082P02AtanH3 : Rat := ((9036432298187434157764591503666278908298066122159 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G026082P02AtanH4 : Rat := ((3321988080202065292073615 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G026082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P02AtanP1 : Rat := ((284213748684993152041 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G026082P02AtanP2 : Rat := ((80777454941576446661028537679064542465681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G026082P02AtanP3 : Rat := ((22958063278178566408333307928628602647911713782234326257604921 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G026082P02AtanP4 : Rat := ((6524997226838413101855577496924524545925275737374437429907621111518674183062793761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G026082P02AtanP5 : Rat := ((1854493921998929995521507906723901609890099797441281431541708694440200750186247335254299981778899216201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G026082P02AtanP6 : Rat := ((527072669484851183087714425843214192366208313197001205430633440776956013846453097062527510922792460368445571796787323416241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G026082P02AtanH6_exact : hsum (-q11EdgeS005G026082P02AtanDown ^ 2) 6 0 = q11EdgeS005G026082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G026082P02AtanDown = N3.frac (16858640179) (549755813888) := by simp only [q11EdgeS005G026082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16858640179 : Int) * (16858640179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (284213748684993152041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P02AtanDown ^ 2) = (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) := pow_two q11EdgeS005G026082P02AtanDown
  have hBridge8 : (q11EdgeS005G026082P02AtanDown ^ 2) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P02AtanDown ^ 2)) = N3.frac (-284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G026082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G026082P02AtanH5_exact : hsum (-q11EdgeS005G026082P02AtanDown ^ 2) 5 1 = q11EdgeS005G026082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G026082P02AtanDown = N3.frac (16858640179) (549755813888) := by simp only [q11EdgeS005G026082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16858640179 : Int) * (16858640179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (284213748684993152041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P02AtanDown ^ 2) = (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) := pow_two q11EdgeS005G026082P02AtanDown
  have hBridge8 : (q11EdgeS005G026082P02AtanDown ^ 2) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P02AtanDown ^ 2)) = N3.frac (-284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-284213748684993152041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH6)) = q11EdgeS005G026082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P02AtanDown ^ 2) 5 0 q11EdgeS005G026082P02AtanH6 q11EdgeS005G026082P02AtanH5 q11EdgeS005G026082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8e295152727e3a45 : q11EdgeS005G026082P02AtanH4 = N3.frac (3321988080202065292073615) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P02AtanH4_exact : hsum (-q11EdgeS005G026082P02AtanDown ^ 2) 4 2 = q11EdgeS005G026082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G026082P02AtanDown = N3.frac (16858640179) (549755813888) := by simp only [q11EdgeS005G026082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16858640179 : Int) * (16858640179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (284213748684993152041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P02AtanDown ^ 2) = (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) := pow_two q11EdgeS005G026082P02AtanDown
  have hBridge8 : (q11EdgeS005G026082P02AtanDown ^ 2) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P02AtanDown ^ 2)) = N3.frac (-284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P02AtanH4 = N3.frac (3321988080202065292073615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8e295152727e3a45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-284213748684993152041 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-284213748684993152041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH5) = N3.frac (-284213748684993152041) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-284213748684993152041 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321988080202065292073615 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH5)) = N3.frac (3321988080202065292073615) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321988080202065292073615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321988080202065292073615 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH5)) = q11EdgeS005G026082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P02AtanDown ^ 2) 4 1 q11EdgeS005G026082P02AtanH5 q11EdgeS005G026082P02AtanH4 q11EdgeS005G026082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5cdc54643a4f819c : q11EdgeS005G026082P02AtanH3 = N3.frac (9036432298187434157764591503666278908298066122159) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P02AtanH3_exact : hsum (-q11EdgeS005G026082P02AtanDown ^ 2) 3 3 = q11EdgeS005G026082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G026082P02AtanDown = N3.frac (16858640179) (549755813888) := by simp only [q11EdgeS005G026082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16858640179 : Int) * (16858640179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (284213748684993152041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P02AtanDown ^ 2) = (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) := pow_two q11EdgeS005G026082P02AtanDown
  have hBridge8 : (q11EdgeS005G026082P02AtanDown ^ 2) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P02AtanDown ^ 2)) = N3.frac (-284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P02AtanH3 = N3.frac (9036432298187434157764591503666278908298066122159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5cdc54643a4f819c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P02AtanH4 = N3.frac (3321988080202065292073615) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8e295152727e3a45
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-284213748684993152041 : Int) * (3321988080202065292073615 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-944154685361092660101199823674610831859498215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH4) = N3.frac (-944154685361092660101199823674610831859498215) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-944154685361092660101199823674610831859498215 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036432298187434157764591503666278908298066122159 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH4)) = N3.frac (9036432298187434157764591503666278908298066122159) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036432298187434157764591503666278908298066122159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036432298187434157764591503666278908298066122159 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH4)) = q11EdgeS005G026082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P02AtanDown ^ 2) 3 2 q11EdgeS005G026082P02AtanH4 q11EdgeS005G026082P02AtanH3 q11EdgeS005G026082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e020f1d6eee30988 : q11EdgeS005G026082P02AtanH2 = N3.frac (19118799481812412826211033220293458221802984701501875711182045492540765917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P02AtanH2_exact : hsum (-q11EdgeS005G026082P02AtanDown ^ 2) 2 4 = q11EdgeS005G026082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G026082P02AtanDown = N3.frac (16858640179) (549755813888) := by simp only [q11EdgeS005G026082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16858640179 : Int) * (16858640179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (284213748684993152041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P02AtanDown ^ 2) = (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) := pow_two q11EdgeS005G026082P02AtanDown
  have hBridge8 : (q11EdgeS005G026082P02AtanDown ^ 2) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P02AtanDown ^ 2)) = N3.frac (-284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P02AtanH2 = N3.frac (19118799481812412826211033220293458221802984701501875711182045492540765917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e020f1d6eee30988
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P02AtanH3 = N3.frac (9036432298187434157764591503666278908298066122159) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5cdc54643a4f819c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-284213748684993152041 : Int) * (9036432298187434157764591503666278908298066122159 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2568278298205998511622005987691266478297873870887163945694331166176519 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH3) = N3.frac (-2568278298205998511622005987691266478297873870887163945694331166176519) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2568278298205998511622005987691266478297873870887163945694331166176519 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19118799481812412826211033220293458221802984701501875711182045492540765917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH3)) = N3.frac (19118799481812412826211033220293458221802984701501875711182045492540765917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19118799481812412826211033220293458221802984701501875711182045492540765917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19118799481812412826211033220293458221802984701501875711182045492540765917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH3)) = q11EdgeS005G026082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P02AtanDown ^ 2) 2 3 q11EdgeS005G026082P02AtanH3 q11EdgeS005G026082P02AtanH2 q11EdgeS005G026082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7ad98f5a0cec0f83 : q11EdgeS005G026082P02AtanH1 = N3.frac (9631538934050210925403117105878361008345450573952338806683815443031837478408411774033736806384283) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P02AtanH1_exact : hsum (-q11EdgeS005G026082P02AtanDown ^ 2) 1 5 = q11EdgeS005G026082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G026082P02AtanDown = N3.frac (16858640179) (549755813888) := by simp only [q11EdgeS005G026082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16858640179 : Int) * (16858640179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (284213748684993152041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P02AtanDown ^ 2) = (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) := pow_two q11EdgeS005G026082P02AtanDown
  have hBridge8 : (q11EdgeS005G026082P02AtanDown ^ 2) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P02AtanDown ^ 2)) = N3.frac (-284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P02AtanH1 = N3.frac (9631538934050210925403117105878361008345450573952338806683815443031837478408411774033736806384283) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7ad98f5a0cec0f83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P02AtanH2 = N3.frac (19118799481812412826211033220293458221802984701501875711182045492540765917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e020f1d6eee30988
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-284213748684993152041 : Int) * (19118799481812412826211033220293458221802984701501875711182045492540765917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5433825671082610402547232503797946209720220273965682725688686009817925015962582515174171786597 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH2) = N3.frac (-5433825671082610402547232503797946209720220273965682725688686009817925015962582515174171786597) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5433825671082610402547232503797946209720220273965682725688686009817925015962582515174171786597 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631538934050210925403117105878361008345450573952338806683815443031837478408411774033736806384283 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH2)) = N3.frac (9631538934050210925403117105878361008345450573952338806683815443031837478408411774033736806384283) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9631538934050210925403117105878361008345450573952338806683815443031837478408411774033736806384283 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631538934050210925403117105878361008345450573952338806683815443031837478408411774033736806384283 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH2)) = q11EdgeS005G026082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P02AtanDown ^ 2) 1 4 q11EdgeS005G026082P02AtanH2 q11EdgeS005G026082P02AtanH1 q11EdgeS005G026082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_29b01e1d5a524b63 : q11EdgeS005G026082P02AtanH0 = N3.frac (8735051478326387836634259897079950418895281796795004246403746105557032589735373410178351212006066839093476172185947744557) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P02AtanH0_exact : hsum (-q11EdgeS005G026082P02AtanDown ^ 2) 0 6 = q11EdgeS005G026082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G026082P02AtanDown = N3.frac (16858640179) (549755813888) := by simp only [q11EdgeS005G026082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16858640179 : Int) * (16858640179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (284213748684993152041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P02AtanDown ^ 2) = (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) := pow_two q11EdgeS005G026082P02AtanDown
  have hBridge8 : (q11EdgeS005G026082P02AtanDown ^ 2) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P02AtanDown ^ 2)) = N3.frac (-284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P02AtanH0 = N3.frac (8735051478326387836634259897079950418895281796795004246403746105557032589735373410178351212006066839093476172185947744557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_29b01e1d5a524b63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P02AtanH1 = N3.frac (9631538934050210925403117105878361008345450573952338806683815443031837478408411774033736806384283) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7ad98f5a0cec0f83
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-284213748684993152041 : Int) * (9631538934050210925403117105878361008345450573952338806683815443031837478408411774033736806384283 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2737415786051873480740035527897378519201183823413206680467439768498670311848015008876472677212053411801650944491771603 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH1) = N3.frac (-2737415786051873480740035527897378519201183823413206680467439768498670311848015008876472677212053411801650944491771603) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2737415786051873480740035527897378519201183823413206680467439768498670311848015008876472677212053411801650944491771603 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735051478326387836634259897079950418895281796795004246403746105557032589735373410178351212006066839093476172185947744557 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH1)) = N3.frac (8735051478326387836634259897079950418895281796795004246403746105557032589735373410178351212006066839093476172185947744557) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735051478326387836634259897079950418895281796795004246403746105557032589735373410178351212006066839093476172185947744557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735051478326387836634259897079950418895281796795004246403746105557032589735373410178351212006066839093476172185947744557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P02AtanDown ^ 2)) * q11EdgeS005G026082P02AtanH1)) = q11EdgeS005G026082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P02AtanDown ^ 2) 0 5 q11EdgeS005G026082P02AtanH1 q11EdgeS005G026082P02AtanH0 q11EdgeS005G026082P02AtanH1_exact hBridge33
theorem q11EdgeS005G026082P02AtanP0_exact : (q11EdgeS005G026082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G026082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_842ceabe6d92f38b : q11EdgeS005G026082P02AtanP1 = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P02AtanP1_exact : (q11EdgeS005G026082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G026082P02AtanP1 = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_842ceabe6d92f38b
  have hBridge2 : q11EdgeS005G026082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P02AtanDown = N3.frac (16858640179) (549755813888) := by simp only [q11EdgeS005G026082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16858640179 : Int) * (16858640179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (284213748684993152041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P02AtanDown ^ 2) = (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) := pow_two q11EdgeS005G026082P02AtanDown
  have hBridge10 : (q11EdgeS005G026082P02AtanDown ^ 2) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (284213748684993152041 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (284213748684993152041 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P02AtanP0 * (q11EdgeS005G026082P02AtanDown ^ 2)) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (284213748684993152041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (284213748684993152041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P02AtanP0 * (q11EdgeS005G026082P02AtanDown ^ 2)) = q11EdgeS005G026082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P02AtanDown ^ 2) 0 q11EdgeS005G026082P02AtanP0 q11EdgeS005G026082P02AtanP1 q11EdgeS005G026082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b2752399029f23bc : q11EdgeS005G026082P02AtanP2 = N3.frac (80777454941576446661028537679064542465681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P02AtanP2_exact : (q11EdgeS005G026082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G026082P02AtanP2 = N3.frac (80777454941576446661028537679064542465681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b2752399029f23bc
  have hBridge2 : q11EdgeS005G026082P02AtanP1 = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_842ceabe6d92f38b
  have hBridge3 : q11EdgeS005G026082P02AtanDown = N3.frac (16858640179) (549755813888) := by simp only [q11EdgeS005G026082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16858640179 : Int) * (16858640179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (284213748684993152041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P02AtanDown ^ 2) = (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) := pow_two q11EdgeS005G026082P02AtanDown
  have hBridge10 : (q11EdgeS005G026082P02AtanDown ^ 2) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (284213748684993152041 : Int) * (284213748684993152041 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (80777454941576446661028537679064542465681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P02AtanP1 * (q11EdgeS005G026082P02AtanDown ^ 2)) = N3.frac (80777454941576446661028537679064542465681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80777454941576446661028537679064542465681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (80777454941576446661028537679064542465681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P02AtanP1 * (q11EdgeS005G026082P02AtanDown ^ 2)) = q11EdgeS005G026082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P02AtanDown ^ 2) 1 q11EdgeS005G026082P02AtanP1 q11EdgeS005G026082P02AtanP2 q11EdgeS005G026082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_30936336dcba0e23 : q11EdgeS005G026082P02AtanP3 = N3.frac (22958063278178566408333307928628602647911713782234326257604921) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P02AtanP3_exact : (q11EdgeS005G026082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G026082P02AtanP3 = N3.frac (22958063278178566408333307928628602647911713782234326257604921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_30936336dcba0e23
  have hBridge2 : q11EdgeS005G026082P02AtanP2 = N3.frac (80777454941576446661028537679064542465681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b2752399029f23bc
  have hBridge3 : q11EdgeS005G026082P02AtanDown = N3.frac (16858640179) (549755813888) := by simp only [q11EdgeS005G026082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16858640179 : Int) * (16858640179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (284213748684993152041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P02AtanDown ^ 2) = (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) := pow_two q11EdgeS005G026082P02AtanDown
  have hBridge10 : (q11EdgeS005G026082P02AtanDown ^ 2) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80777454941576446661028537679064542465681 : Int) * (284213748684993152041 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (22958063278178566408333307928628602647911713782234326257604921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P02AtanP2 * (q11EdgeS005G026082P02AtanDown ^ 2)) = N3.frac (22958063278178566408333307928628602647911713782234326257604921) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22958063278178566408333307928628602647911713782234326257604921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (22958063278178566408333307928628602647911713782234326257604921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P02AtanP2 * (q11EdgeS005G026082P02AtanDown ^ 2)) = q11EdgeS005G026082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P02AtanDown ^ 2) 2 q11EdgeS005G026082P02AtanP2 q11EdgeS005G026082P02AtanP3 q11EdgeS005G026082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2a5429dcffa2b7d7 : q11EdgeS005G026082P02AtanP4 = N3.frac (6524997226838413101855577496924524545925275737374437429907621111518674183062793761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P02AtanP4_exact : (q11EdgeS005G026082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G026082P02AtanP4 = N3.frac (6524997226838413101855577496924524545925275737374437429907621111518674183062793761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2a5429dcffa2b7d7
  have hBridge2 : q11EdgeS005G026082P02AtanP3 = N3.frac (22958063278178566408333307928628602647911713782234326257604921) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_30936336dcba0e23
  have hBridge3 : q11EdgeS005G026082P02AtanDown = N3.frac (16858640179) (549755813888) := by simp only [q11EdgeS005G026082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16858640179 : Int) * (16858640179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (284213748684993152041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P02AtanDown ^ 2) = (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) := pow_two q11EdgeS005G026082P02AtanDown
  have hBridge10 : (q11EdgeS005G026082P02AtanDown ^ 2) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22958063278178566408333307928628602647911713782234326257604921 : Int) * (284213748684993152041 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6524997226838413101855577496924524545925275737374437429907621111518674183062793761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P02AtanP3 * (q11EdgeS005G026082P02AtanDown ^ 2)) = N3.frac (6524997226838413101855577496924524545925275737374437429907621111518674183062793761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6524997226838413101855577496924524545925275737374437429907621111518674183062793761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6524997226838413101855577496924524545925275737374437429907621111518674183062793761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P02AtanP3 * (q11EdgeS005G026082P02AtanDown ^ 2)) = q11EdgeS005G026082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P02AtanDown ^ 2) 3 q11EdgeS005G026082P02AtanP3 q11EdgeS005G026082P02AtanP4 q11EdgeS005G026082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d5c479264f31f8d0 : q11EdgeS005G026082P02AtanP5 = N3.frac (1854493921998929995521507906723901609890099797441281431541708694440200750186247335254299981778899216201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P02AtanP5_exact : (q11EdgeS005G026082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G026082P02AtanP5 = N3.frac (1854493921998929995521507906723901609890099797441281431541708694440200750186247335254299981778899216201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d5c479264f31f8d0
  have hBridge2 : q11EdgeS005G026082P02AtanP4 = N3.frac (6524997226838413101855577496924524545925275737374437429907621111518674183062793761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2a5429dcffa2b7d7
  have hBridge3 : q11EdgeS005G026082P02AtanDown = N3.frac (16858640179) (549755813888) := by simp only [q11EdgeS005G026082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16858640179 : Int) * (16858640179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (284213748684993152041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P02AtanDown ^ 2) = (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) := pow_two q11EdgeS005G026082P02AtanDown
  have hBridge10 : (q11EdgeS005G026082P02AtanDown ^ 2) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6524997226838413101855577496924524545925275737374437429907621111518674183062793761 : Int) * (284213748684993152041 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1854493921998929995521507906723901609890099797441281431541708694440200750186247335254299981778899216201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P02AtanP4 * (q11EdgeS005G026082P02AtanDown ^ 2)) = N3.frac (1854493921998929995521507906723901609890099797441281431541708694440200750186247335254299981778899216201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1854493921998929995521507906723901609890099797441281431541708694440200750186247335254299981778899216201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1854493921998929995521507906723901609890099797441281431541708694440200750186247335254299981778899216201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P02AtanP4 * (q11EdgeS005G026082P02AtanDown ^ 2)) = q11EdgeS005G026082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P02AtanDown ^ 2) 4 q11EdgeS005G026082P02AtanP4 q11EdgeS005G026082P02AtanP5 q11EdgeS005G026082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cd7762061c66c078 : q11EdgeS005G026082P02AtanP6 = N3.frac (527072669484851183087714425843214192366208313197001205430633440776956013846453097062527510922792460368445571796787323416241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P02AtanP6_exact : (q11EdgeS005G026082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G026082P02AtanP6 = N3.frac (527072669484851183087714425843214192366208313197001205430633440776956013846453097062527510922792460368445571796787323416241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cd7762061c66c078
  have hBridge2 : q11EdgeS005G026082P02AtanP5 = N3.frac (1854493921998929995521507906723901609890099797441281431541708694440200750186247335254299981778899216201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d5c479264f31f8d0
  have hBridge3 : q11EdgeS005G026082P02AtanDown = N3.frac (16858640179) (549755813888) := by simp only [q11EdgeS005G026082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16858640179 : Int) * (16858640179 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (284213748684993152041 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P02AtanDown ^ 2) = (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanDown) := pow_two q11EdgeS005G026082P02AtanDown
  have hBridge10 : (q11EdgeS005G026082P02AtanDown ^ 2) = N3.frac (284213748684993152041) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1854493921998929995521507906723901609890099797441281431541708694440200750186247335254299981778899216201 : Int) * (284213748684993152041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (527072669484851183087714425843214192366208313197001205430633440776956013846453097062527510922792460368445571796787323416241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P02AtanP5 * (q11EdgeS005G026082P02AtanDown ^ 2)) = N3.frac (527072669484851183087714425843214192366208313197001205430633440776956013846453097062527510922792460368445571796787323416241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (527072669484851183087714425843214192366208313197001205430633440776956013846453097062527510922792460368445571796787323416241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (527072669484851183087714425843214192366208313197001205430633440776956013846453097062527510922792460368445571796787323416241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P02AtanP5 * (q11EdgeS005G026082P02AtanDown ^ 2)) = q11EdgeS005G026082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P02AtanDown ^ 2) 5 q11EdgeS005G026082P02AtanP5 q11EdgeS005G026082P02AtanP6 q11EdgeS005G026082P02AtanP5_exact hBridge19
def q11EdgeS005G026082P02AtanSeries : QI := ⟨((578590134543675764434889626280160848005038652699949902294325474448455146437925158608952887294895911883846659302545641367426486191319313120161182042201458981 : Rat) / (45045 * 2 ^ 507)), ((578590134560841189722173763493558465958389495500765217151684985656132620851392942723516262728851059203233082624115264407897005357386295995599815198825314011 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G026082P02AtanShifted : QI := ⟨((889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G026082P02AtanPositive : QI := ⟨((889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G026082P02AtanValue : QI := ⟨((-271746327269 : Rat) / 549755813888), ((-67936581817 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f886482c813edba5 : q11EdgeS005G026082P02AtanSeries.lo = N3.frac (578590134543675764434889626280160848005038652699949902294325474448455146437925158608952887294895911883846659302545641367426486191319313120161182042201458981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5812bd8ee63017b : q11EdgeS005G026082P02AtanSeries.hi = N3.frac (578590134560841189722173763493558465958389495500765217151684985656132620851392942723516262728851059203233082624115264407897005357386295995599815198825314011) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P02AtanSeries_exact : atser q11EdgeS005G026082P02AtanRatio = q11EdgeS005G026082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G026082P02AtanRatio q11EdgeS005G026082P02AtanDown q11EdgeS005G026082P02AtanUp q11EdgeS005G026082P02AtanH0 q11EdgeS005G026082P02AtanP6 q11EdgeS005G026082P02AtanSeries
    q11EdgeS005G026082P02AtanDown_exact q11EdgeS005G026082P02AtanUp_exact q11EdgeS005G026082P02AtanH0_exact q11EdgeS005G026082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P02AtanDown = N3.frac (16858640179) (549755813888) := by simp only [q11EdgeS005G026082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P02AtanUp = N3.frac (33717280359) (1099511627776) := by simp only [q11EdgeS005G026082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P02AtanH0 = N3.frac (8735051478326387836634259897079950418895281796795004246403746105557032589735373410178351212006066839093476172185947744557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_29b01e1d5a524b63
  have hBridge7 : q11EdgeS005G026082P02AtanP6 = N3.frac (527072669484851183087714425843214192366208313197001205430633440776956013846453097062527510922792460368445571796787323416241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cd7762061c66c078
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (16858640179 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G026082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16858640179 : Int) * (8735051478326387836634259897079950418895281796795004246403746105557032589735373410178351212006066839093476172185947744557 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (147261089818146589658619222028840456907315878492975572014897810351258564793325189150400999298698825605300805333193140905583068755703 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanH0) = N3.frac (147261089818146589658619222028840456907315878492975572014897810351258564793325189150400999298698825605300805333193140905583068755703) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16858640179 : Int) * (527072669484851183087714425843214192366208313197001205430633440776956013846453097062527510922792460368445571796787323416241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8885728483030099387038227700798326737927994550746780464184309922103407632347494518777313170935850339245741660467947993662908063747139 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanP6) = N3.frac (8885728483030099387038227700798326737927994550746780464184309922103407632347494518777313170935850339245741660467947993662908063747139) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (8885728483030099387038227700798326737927994550746780464184309922103407632347494518777313170935850339245741660467947993662908063747139 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (8885728483030099387038227700798326737927994550746780464184309922103407632347494518777313170935850339245741660467947993662908063747139 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanP6) / (13 : Rat)) = N3.frac (8885728483030099387038227700798326737927994550746780464184309922103407632347494518777313170935850339245741660467947993662908063747139) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((147261089818146589658619222028840456907315878492975572014897810351258564793325189150400999298698825605300805333193140905583068755703 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (8885728483030099387038227700798326737927994550746780464184309922103407632347494518777313170935850339245741660467947993662908063747139 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (578590134543675764434889626280160848005038652699949902294325474448455146437925158608952887294895911883846659302545641367426486191319313120161182042201458981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanH0) - ((q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanP6) / (13 : Rat))) = N3.frac (578590134543675764434889626280160848005038652699949902294325474448455146437925158608952887294895911883846659302545641367426486191319313120161182042201458981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((147261089818146589658619222028840456907315878492975572014897810351258564793325189150400999298698825605300805333193140905583068755703 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (8885728483030099387038227700798326737927994550746780464184309922103407632347494518777313170935850339245741660467947993662908063747139 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (578590134543675764496467724667559436757213570666482306588166476685130335054722426369129502187064048898973439577131084218399475898362192716245134923969132251 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanH0) + ((q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanP6) / (13 : Rat))) = N3.frac (578590134543675764496467724667559436757213570666482306588166476685130335054722426369129502187064048898973439577131084218399475898362192716245134923969132251) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((33717280359 : Int) * 549755813888 - (16858640179 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G026082P02AtanUp - q11EdgeS005G026082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((578590134543675764496467724667559436757213570666482306588166476685130335054722426369129502187064048898973439577131084218399475898362192716245134923969132251 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (578590134560841189722173763493558465958389495500765217151684985656132620851392942723516262728851059203233082624115264407897005357386295995599815198825314011 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanH0) + ((q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P02AtanUp - q11EdgeS005G026082P02AtanDown)) = N3.frac (578590134560841189722173763493558465958389495500765217151684985656132620851392942723516262728851059203233082624115264407897005357386295995599815198825314011) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G026082P02AtanSeries.lo = N3.frac (578590134543675764434889626280160848005038652699949902294325474448455146437925158608952887294895911883846659302545641367426486191319313120161182042201458981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f886482c813edba5
  have hBridge52 : q11EdgeS005G026082P02AtanSeries.hi = N3.frac (578590134560841189722173763493558465958389495500765217151684985656132620851392942723516262728851059203233082624115264407897005357386295995599815198825314011) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c5812bd8ee63017b
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (578590134543675764434889626280160848005038652699949902294325474448455146437925158608952887294895911883846659302545641367426486191319313120161182042201458981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (578590134543675764434889626280160848005038652699949902294325474448455146437925158608952887294895911883846659302545641367426486191319313120161182042201458981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanH0) - ((q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanP6) / (13 : Rat))) = q11EdgeS005G026082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (578590134560841189722173763493558465958389495500765217151684985656132620851392942723516262728851059203233082624115264407897005357386295995599815198825314011 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (578590134560841189722173763493558465958389495500765217151684985656132620851392942723516262728851059203233082624115264407897005357386295995599815198825314011 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanH0) + ((q11EdgeS005G026082P02AtanDown * q11EdgeS005G026082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P02AtanUp - q11EdgeS005G026082P02AtanDown)) = q11EdgeS005G026082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_84be44b8315da7e5 : q11EdgeS005G026082P02AtanShifted.lo = N3.frac (889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_abe7d3a3b4644b39 : q11EdgeS005G026082P02AtanShifted.hi = N3.frac (177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P02AtanShifted_exact : atanS q11EdgeS005G026082P02AtanReduced = q11EdgeS005G026082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G026082P02AtanReduced q11EdgeS005G026082P02AtanRatio q11EdgeS005G026082P02AtanIndex q11EdgeS005G026082P02AtanSeries q11EdgeS005G026082P02AtanShifted
    q11EdgeS005G026082P02AtanIndex_exact q11EdgeS005G026082P02AtanRatio_exact q11EdgeS005G026082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P02AtanSeries.lo = N3.frac (578590134543675764434889626280160848005038652699949902294325474448455146437925158608952887294895911883846659302545641367426486191319313120161182042201458981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f886482c813edba5
  have hBridge9 : q11EdgeS005G026082P02AtanSeries.hi = N3.frac (578590134560841189722173763493558465958389495500765217151684985656132620851392942723516262728851059203233082624115264407897005357386295995599815198825314011) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c5812bd8ee63017b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (578590134543675764434889626280160848005038652699949902294325474448455146437925158608952887294895911883846659302545641367426486191319313120161182042201458981 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G026082P02AtanSeries.lo) = N3.frac (889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (578590134560841189722173763493558465958389495500765217151684985656132620851392942723516262728851059203233082624115264407897005357386295995599815198825314011 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G026082P02AtanSeries.hi) = N3.frac (177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G026082P02AtanShifted.lo = N3.frac (889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84be44b8315da7e5
  have hBridge21 : q11EdgeS005G026082P02AtanShifted.hi = N3.frac (177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_abe7d3a3b4644b39
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G026082P02AtanSeries.lo) = q11EdgeS005G026082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G026082P02AtanSeries.hi) = q11EdgeS005G026082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G026082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_123f213d1cd5ef9a : q11EdgeS005G026082P02AtanPositive.lo = N3.frac (889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_efb6202ad55217f5 : q11EdgeS005G026082P02AtanPositive.hi = N3.frac (177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G026082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P02AtanPositive_exact : atanP q11EdgeS005G026082P02AtanMagnitude = q11EdgeS005G026082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082P02AtanMagnitude q11EdgeS005G026082P02AtanReduced q11EdgeS005G026082P02AtanShifted q11EdgeS005G026082P02AtanPositive
    q11EdgeS005G026082P02AtanReduced_exact q11EdgeS005G026082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P02AtanMagnitude = N3.frac (4484252667126352003411) (8320674243725000000000) := by simp only [q11EdgeS005G026082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (4484252667126352003411 : Int) * 1 ≤ (1 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082P02AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P02AtanShifted.lo = N3.frac (889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_84be44b8315da7e5
  have hBridge10 : q11EdgeS005G026082P02AtanShifted.hi = N3.frac (177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_abe7d3a3b4644b39
  have hBridge11 : q11EdgeS005G026082P02AtanPositive.lo = N3.frac (889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_123f213d1cd5ef9a
  have hBridge12 : q11EdgeS005G026082P02AtanPositive.hi = N3.frac (177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_efb6202ad55217f5
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G026082P02AtanShifted.lo = q11EdgeS005G026082P02AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G026082P02AtanShifted.hi = q11EdgeS005G026082P02AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G026082P02AtanValue_exact : atanI q11EdgeS005G026082P02AtanArgument = q11EdgeS005G026082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G026082P02AtanArgument q11EdgeS005G026082P02AtanMagnitude q11EdgeS005G026082P02AtanPositive q11EdgeS005G026082P02AtanValue
    q11EdgeS005G026082P02AtanMagnitude_exact q11EdgeS005G026082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P02AtanArgument = N3.frac (-4484252667126352003411) (8320674243725000000000) := by simp only [q11EdgeS005G026082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-4484252667126352003411 : Int) * 1 < (0 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P02AtanPositive.lo = N3.frac (889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_123f213d1cd5ef9a
  have hBridge10 : q11EdgeS005G026082P02AtanPositive.hi = N3.frac (177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_efb6202ad55217f5
  have hBridge11 : (-q11EdgeS005G026082P02AtanPositive.hi) = N3.frac (-177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-543492654538 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (-177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 345463228097684322578656342305598319827019560797084552811558745982013823642832978404128784492006325085379747410397292604155953897120609367597008663380327811763723600658432 rfl
  have hInt14 : (-177941942637940404251177362340190708815514186589638601878666378745740238522098680531928281406917522220794994422331936206607342598660401244837256651544079799884527594429743 : Int) * 1099511627776 < ((-543492654538 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14521830331714384781558818567446611353641183743955128443995110648577843493516058033168337843980864267309927117253936396357208507931655110154904240094872188236276399341567 rfl
  have hBridge15 : (rdn (-q11EdgeS005G026082P02AtanPositive.hi)) = N3.frac (-543492654538) 1099511627776 := root129_rdn_cert (-543492654538 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G026082P02AtanPositive.lo) = N3.frac (-889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-543492654536 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (-889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1727316148924392010203501184980750494868142728287456003997899217678261383825342178992997034291697974434278680087466627544426454621741568209689331804692980526807595599527935 rfl
  have hInt19 : (-889709713188064998731419560701046920532706460422863799784753770898208149125416596958092130698688890965334550560041235808884642416258253207670481098818625623544193349037589 : Int) * 1099511627776 ≤ (-543492654536 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 72609143222601526597574619384474161035160994417742402279870065474696951856403003193488577388237972329169692550789517458139357403519754179070232712683019473192404400472064 rfl
  have hBridge20 : (rup (-q11EdgeS005G026082P02AtanPositive.lo)) = N3.frac (-543492654536) 1099511627776 := root129_rup_cert (-543492654536 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G026082P02AtanValue.lo = N3.frac (-271746327269) (549755813888) := by simp only [q11EdgeS005G026082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G026082P02AtanValue.hi = N3.frac (-67936581817) (137438953472) := by simp only [q11EdgeS005G026082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-543492654538 : Int) * 549755813888 = (-271746327269 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G026082P02AtanPositive.hi)) = q11EdgeS005G026082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-543492654536 : Int) * 137438953472 = (-67936581817 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G026082P02AtanPositive.lo)) = q11EdgeS005G026082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G026082P02 : EV := ⟨⟨((127590180521 : Rat) / 1099511627776), ((127590180525 : Rat) / 1099511627776)⟩, ⟨((-490071069607 : Rat) / 2199023255552), ((-490071069599 : Rat) / 2199023255552)⟩, ⟨((-271746327269 : Rat) / 549755813888), ((-67936581817 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G026082P02AtU_exact : edge q11EdgeS005G026082P02U q11EdgeS005G026082Y = q11EdgeS005G026082P02 := by
  refine q11Edge082_exact q11EdgeS005G026082P02U q11EdgeS005G026082Y q11EdgeS005G026082P02LogArgument q11EdgeS005G026082P02AtanArgument q11EdgeS005G026082P02LogValue q11EdgeS005G026082P02AtanValue q11EdgeS005G026082P02
    q11EdgeS005G026082P02LogArgument_exact q11EdgeS005G026082P02AtanArgument_exact q11EdgeS005G026082P02LogValue_exact q11EdgeS005G026082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P02U = N3.frac (-4484252667126352003411) (11811754332707400805000) := by simp only [q11EdgeS005G026082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (11811754332707400805000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-4484252667126352003411 : Int) * 1 < (0 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge19 : q11EdgeS005G026082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2362350866541480161 ≤ (1664134848745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G026082P02LogValue.lo = N3.frac (-490071069607) (1099511627776) := by simp only [q11EdgeS005G026082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G026082P02LogValue.hi = N3.frac (-490071069599) (1099511627776) := by simp only [q11EdgeS005G026082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-490071069607 : Int) * (2199023255552 : Int) = (-490071069607 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P02LogValue.lo) = N3.frac (-490071069607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-490071069599 : Int) * (2199023255552 : Int) = (-490071069599 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P02LogValue.hi) = N3.frac (-490071069599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G026082P02AtanValue.lo = N3.frac (-271746327269) (549755813888) := by simp only [q11EdgeS005G026082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G026082P02AtanValue.hi = N3.frac (-67936581817) (137438953472) := by simp only [q11EdgeS005G026082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-490071069599 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2689094325151 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P02LogValue.hi) - (1 : Rat)) = N3.frac (-2689094325151) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-4484252667126352003411 : Int) * (-2689094325151 : Int) * (25974322466490669872455205519360000 : Int) = (12058578399712709383060979895090061 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P02LogValue.hi) - (1 : Rat))) = N3.frac (12058578399712709383060979895090061) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (20292439426945835837855629312 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1664134848745000000 : Int) * (-271746327269 : Int) * (20292439426945835837855629312 : Int) = (-7065977081668852873865703125 : Int) * 2362350866541480161 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G026082Y * q11EdgeS005G026082P02AtanValue.lo) = N3.frac (-7065977081668852873865703125) (20292439426945835837855629312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (20292439426945835837855629312 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((12058578399712709383060979895090061 : Int) * 20292439426945835837855629312 + (-7065977081668852873865703125 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (3014127735176577704512879895090061 : Int) * 25974322466490669872455205519360000 * 20292439426945835837855629312 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P02AtanValue.lo)) = N3.frac (3014127735176577704512879895090061) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-490071069607 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2689094325159 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P02LogValue.lo) - (1 : Rat)) = N3.frac (-2689094325159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-4484252667126352003411 : Int) * (-2689094325159 : Int) * (25974322466490669872455205519360000 : Int) = (12058578399748583404397990711117349 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P02LogValue.lo) - (1 : Rat))) = N3.frac (12058578399748583404397990711117349) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5073109856736458959463907328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1664134848745000000 : Int) * (-67936581817 : Int) * (5073109856736458959463907328 : Int) = (-1766494270410712691713515625 : Int) * 2362350866541480161 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G026082Y * q11EdgeS005G026082P02AtanValue.hi) = N3.frac (-1766494270410712691713515625) (5073109856736458959463907328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5073109856736458959463907328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((12058578399748583404397990711117349 : Int) * 5073109856736458959463907328 + (-1766494270410712691713515625 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (3014127735245734422824790711117349 : Int) * 25974322466490669872455205519360000 * 5073109856736458959463907328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P02AtanValue.hi)) = N3.frac (3014127735245734422824790711117349) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt79 : (127590180521 : Int) * 25974322466490669872455205519360000 ≤ (3014127735176577704512879895090061 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3014127735176577704512879895090061 : Int) * 1099511627776 < ((127590180521 : Int)+1) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P02AtanValue.lo))) = N3.frac (127590180521) 1099511627776 := root129_rdn_cert (127590180521 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt83 : ((127590180525 : Int)-1) * 25974322466490669872455205519360000 < (3014127735245734422824790711117349 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3014127735245734422824790711117349 : Int) * 1099511627776 ≤ (127590180525 : Int) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P02AtanValue.hi))) = N3.frac (127590180525) 1099511627776 := root129_rup_cert (127590180525 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G026082P02.g.lo = N3.frac (127590180521) (1099511627776) := by simp only [q11EdgeS005G026082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (127590180521 : Int) * 1099511627776 = (127590180521 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P02AtanValue.lo))) = q11EdgeS005G026082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G026082P02.g.hi = N3.frac (127590180525) (1099511627776) := by simp only [q11EdgeS005G026082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (127590180525 : Int) * 1099511627776 = (127590180525 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P02AtanValue.hi))) = q11EdgeS005G026082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G026082P02.l.lo = N3.frac (-490071069607) (2199023255552) := by simp only [q11EdgeS005G026082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-490071069607 : Int) * 2199023255552 = (-490071069607 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P02LogValue.lo) = q11EdgeS005G026082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G026082P02.l.hi = N3.frac (-490071069599) (2199023255552) := by simp only [q11EdgeS005G026082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-490071069599 : Int) * 2199023255552 = (-490071069599 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P02LogValue.hi) = q11EdgeS005G026082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G026082P02.a.lo = N3.frac (-271746327269) (549755813888) := by simp only [q11EdgeS005G026082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-271746327269 : Int) * 549755813888 = (-271746327269 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G026082P02AtanValue.lo = q11EdgeS005G026082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G026082P02.a.hi = N3.frac (-67936581817) (137438953472) := by simp only [q11EdgeS005G026082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-67936581817 : Int) * 137438953472 = (-67936581817 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G026082P02AtanValue.hi = q11EdgeS005G026082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G026082P02_exact : edge (q11EdgeS005G026082X - pinnedEdge 2) q11EdgeS005G026082Y = q11EdgeS005G026082P02 := by
  rw [q11EdgeS005G026082P02U_exact]
  exact q11EdgeS005G026082P02AtU_exact

end Li2Lean.P0.Q11Data
end
