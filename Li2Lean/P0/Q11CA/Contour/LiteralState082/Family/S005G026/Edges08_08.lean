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

def q11EdgeS005G026082P08U : Rat := ((-13343068416656902607161 : Rat) / 11811754332707400805000)
def q11EdgeS005G026082P08LogArgument : Rat := ((247271094641775542618303135089246919088479921 : Rat) / 139517540416232055270338490418914648025000000)
def q11EdgeS005G026082P08AtanArgument : Rat := ((-13343068416656902607161 : Rat) / 8320674243725000000000)
theorem q11EdgeS005G026082P08U_exact : q11EdgeS005G026082X - pinnedEdge 8 = q11EdgeS005G026082P08U := by
  have hBridge1 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1421624499227348399089 : Int) * 32 - (40 : Int) * 11811754332707400805000) * (11811754332707400805000 : Int) = (-13343068416656902607161 : Int) * 11811754332707400805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082X - pinnedEdge 8) = N3.frac (-13343068416656902607161) (11811754332707400805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G026082P08U = N3.frac (-13343068416656902607161) (11811754332707400805000) := by simp only [q11EdgeS005G026082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-13343068416656902607161 : Int) * 11811754332707400805000 = (-13343068416656902607161 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G026082X - pinnedEdge 8) = q11EdgeS005G026082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G026082P08LogArgument_exact : q11EdgeS005G026082P08U ^ 2 + q11EdgeS005G026082Y ^ 2 = q11EdgeS005G026082P08LogArgument := by
  have hBridge1 : q11EdgeS005G026082P08U = N3.frac (-13343068416656902607161) (11811754332707400805000) := by simp only [q11EdgeS005G026082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-13343068416656902607161 : Int) * (-13343068416656902607161 : Int) * (139517540416232055270338490418914648025000000 : Int) = (178037474771586941916427510089246919088479921 : Int) * 11811754332707400805000 * 11811754332707400805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P08U * q11EdgeS005G026082P08U) = N3.frac (178037474771586941916427510089246919088479921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P08U ^ 2) = (q11EdgeS005G026082P08U * q11EdgeS005G026082P08U) := pow_two q11EdgeS005G026082P08U
  have hBridge8 : (q11EdgeS005G026082P08U ^ 2) = N3.frac (178037474771586941916427510089246919088479921) (139517540416232055270338490418914648025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((178037474771586941916427510089246919088479921 : Int) * 5580701616649282210813539616756585921 + (2769344794807544028075025000000000000 : Int) * 139517540416232055270338490418914648025000000) * (139517540416232055270338490418914648025000000 : Int) = (247271094641775542618303135089246919088479921 : Int) * 139517540416232055270338490418914648025000000 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G026082P08U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = N3.frac (247271094641775542618303135089246919088479921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082P08LogArgument = N3.frac (247271094641775542618303135089246919088479921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (247271094641775542618303135089246919088479921 : Int) * 139517540416232055270338490418914648025000000 = (247271094641775542618303135089246919088479921 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G026082P08U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = q11EdgeS005G026082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G026082P08AtanArgument_exact : q11EdgeS005G026082P08U / q11EdgeS005G026082Y = q11EdgeS005G026082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G026082P08U = N3.frac (-13343068416656902607161) (11811754332707400805000) := by simp only [q11EdgeS005G026082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1664134848745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-13343068416656902607161 : Int) * 2362350866541480161 * (8320674243725000000000 : Int) = (-13343068416656902607161 : Int) * 11811754332707400805000 * (1664134848745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P08U / q11EdgeS005G026082Y) = N3.frac (-13343068416656902607161) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G026082P08AtanArgument = N3.frac (-13343068416656902607161) (8320674243725000000000) := by simp only [q11EdgeS005G026082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-13343068416656902607161 : Int) * 8320674243725000000000 = (-13343068416656902607161 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P08U / q11EdgeS005G026082Y) = q11EdgeS005G026082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G026082P08LogK : Int := 1
def q11EdgeS005G026082P08LogDown : Rat := ((487174306113 : Rat) / 549755813888)
def q11EdgeS005G026082P08LogUp : Rat := ((974348612227 : Rat) / 1099511627776)
def q11EdgeS005G026082P08LogY : Rat := ((-62581507775 : Rat) / 1036930120001)
theorem q11EdgeS005G026082P08LogK_exact : logRed q11EdgeS005G026082P08LogArgument = q11EdgeS005G026082P08LogK := by
  have hBridge1 : q11EdgeS005G026082P08LogArgument = N3.frac (247271094641775542618303135089246919088479921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139517540416232055270338490418914648025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (7988267246251577002577404190694721455998481 : Int) * 247271094641775542618303135089246919088479921 + (-14157844098876176025777227697375540078467423 : Int) * 139517540416232055270338490418914648025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G026082P08LogArgument.num = (247271094641775542618303135089246919088479921 : Int) ∧ q11EdgeS005G026082P08LogArgument.den = (139517540416232055270338490418914648025000000 : Nat) := N3.canonical hInt2 (7988267246251577002577404190694721455998481) (-14157844098876176025777227697375540078467423) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 247271094641775542618303135089246919088479921 := by decide +kernel
  have hInt6 : (247271094641775542618303135089246919088479921 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 247271094641775542618303135089246919088479921 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 139517540416232055270338490418914648025000000 := by decide +kernel
  have hInt9 : (139517540416232055270338490418914648025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 139517540416232055270338490418914648025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (279035080832464110540676980837829296050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (247271094641775542618303135089246919088479921 : Int) * 1 * (279035080832464110540676980837829296050000000 : Int) = (247271094641775542618303135089246919088479921 : Int) * 139517540416232055270338490418914648025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P08LogArgument / pow2z (1 : Int)) = N3.frac (247271094641775542618303135089246919088479921) (279035080832464110540676980837829296050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (279035080832464110540676980837829296050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (247271094641775542618303135089246919088479921 : Int) * 3 ≤ (4 : Int) * 279035080832464110540676980837829296050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G026082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (279035080832464110540676980837829296050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 279035080832464110540676980837829296050000000 ≤ (247271094641775542618303135089246919088479921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G026082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 146 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G026082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G026082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 247271094641775542618303135089246919088479921 : Int) - (Nat.log2 139517540416232055270338490418914648025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G026082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G026082P08LogDown_exact : rdn (q11EdgeS005G026082P08LogArgument / pow2z q11EdgeS005G026082P08LogK) = q11EdgeS005G026082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G026082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G026082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P08LogArgument = N3.frac (247271094641775542618303135089246919088479921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (279035080832464110540676980837829296050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (247271094641775542618303135089246919088479921 : Int) * 1 * (279035080832464110540676980837829296050000000 : Int) = (247271094641775542618303135089246919088479921 : Int) * 139517540416232055270338490418914648025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P08LogArgument / pow2z q11EdgeS005G026082P08LogK) = N3.frac (247271094641775542618303135089246919088479921) (279035080832464110540676980837829296050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (279035080832464110540676980837829296050000000 : Nat) := by decide +kernel
  have hInt17 : (974348612226 : Int) * 279035080832464110540676980837829296050000000 ≤ (247271094641775542618303135089246919088479921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (247271094641775542618303135089246919088479921 : Int) * 1099511627776 < ((974348612226 : Int)+1) * 279035080832464110540676980837829296050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G026082P08LogArgument / pow2z q11EdgeS005G026082P08LogK)) = N3.frac (974348612226) 1099511627776 := root129_rdn_cert (974348612226 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082P08LogDown = N3.frac (487174306113) (549755813888) := by simp only [q11EdgeS005G026082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (974348612226 : Int) * 549755813888 = (487174306113 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G026082P08LogArgument / pow2z q11EdgeS005G026082P08LogK)) = q11EdgeS005G026082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082P08LogUp_exact : rup (q11EdgeS005G026082P08LogArgument / pow2z q11EdgeS005G026082P08LogK) = q11EdgeS005G026082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G026082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G026082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P08LogArgument = N3.frac (247271094641775542618303135089246919088479921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (279035080832464110540676980837829296050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (247271094641775542618303135089246919088479921 : Int) * 1 * (279035080832464110540676980837829296050000000 : Int) = (247271094641775542618303135089246919088479921 : Int) * 139517540416232055270338490418914648025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P08LogArgument / pow2z q11EdgeS005G026082P08LogK) = N3.frac (247271094641775542618303135089246919088479921) (279035080832464110540676980837829296050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (279035080832464110540676980837829296050000000 : Nat) := by decide +kernel
  have hInt17 : ((974348612227 : Int)-1) * 279035080832464110540676980837829296050000000 < (247271094641775542618303135089246919088479921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (247271094641775542618303135089246919088479921 : Int) * 1099511627776 ≤ (974348612227 : Int) * 279035080832464110540676980837829296050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G026082P08LogArgument / pow2z q11EdgeS005G026082P08LogK)) = N3.frac (974348612227) 1099511627776 := root129_rup_cert (974348612227 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082P08LogUp = N3.frac (974348612227) (1099511627776) := by simp only [q11EdgeS005G026082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (974348612227 : Int) * 1099511627776 = (974348612227 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G026082P08LogArgument / pow2z q11EdgeS005G026082P08LogK)) = q11EdgeS005G026082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082P08LogY_exact : logCoordinate q11EdgeS005G026082P08LogDown = q11EdgeS005G026082P08LogY := by
  have hBridge1 : q11EdgeS005G026082P08LogDown = N3.frac (487174306113) (549755813888) := by simp only [q11EdgeS005G026082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((487174306113 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-62581507775 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082P08LogDown - (1 : Rat)) = N3.frac (-62581507775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((487174306113 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1036930120001 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P08LogDown + (1 : Rat)) = N3.frac (1036930120001) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-62581507775 : Int) * 549755813888 * (1036930120001 : Int) = (-62581507775 : Int) * 549755813888 * (1036930120001 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G026082P08LogDown - (1 : Rat)) / (q11EdgeS005G026082P08LogDown + (1 : Rat))) = N3.frac (-62581507775) (1036930120001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G026082P08LogDown = ((q11EdgeS005G026082P08LogDown - (1 : Rat)) / (q11EdgeS005G026082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G026082P08LogDown = N3.frac (-62581507775) (1036930120001) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G026082P08LogY = N3.frac (-62581507775) (1036930120001) := by simp only [q11EdgeS005G026082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-62581507775 : Int) * 1036930120001 = (-62581507775 : Int) * 1036930120001 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G026082P08LogDown = q11EdgeS005G026082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G026082P08LogH0 : Rat := ((997140289048689628771111289348960165477010104292600850583173414413900662449957043464538187195466882309206247563397518195068 : Rat) / 995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693)
def q11EdgeS005G026082P08LogH1 : Rat := ((309427187262467961105775877686077812651922658671358543882086186856229119031763502953339461236076231 : Rat) / 926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693)
def q11EdgeS005G026082P08LogH2 : Rat := ((863697837533726501869402090414272578609372807328720047710013196427760457568 : Rat) / 4307250968803205942023810106084957936575376135998608117646415026217194803465)
def q11EdgeS005G026082P08LogH3 : Rat := ((114779791717322399558858275251711105190443369327599 : Rat) / 801182018501464480632218858217274252335845492640693)
def q11EdgeS005G026082P08LogH4 : Rat := ((11862712817456702331695636 : Rat) / 106447183302763537763760099)
def q11EdgeS005G026082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P08LogP1 : Rat := ((3916445115392385450625 : Rat) / 1075224073765288260240001)
def q11EdgeS005G026082P08LogP2 : Rat := ((15338542341880875387748676235612184312890625 : Rat) / 1156106808804422049974341786749313495434120480001)
def q11EdgeS005G026082P08LogP3 : Rat := ((60072559232098635173021603989771164215658035424901018886962890625 : Rat) / 1243073872670477905345976942593061453557107109956308259061014437580720001)
def q11EdgeS005G026082P08LogP4 : Rat := ((235270881173672449146031667662017342984663375511742397689470549816543116650543212890625 : Rat) / 1336582953363944481608400364444453477791076744929547271078374186184402937001714418146298640960001)
def q11EdgeS005G026082P08LogP5 : Rat := ((921425493366691800796333939294524326323645312265976459633422852461665295900325910128558649787998199462890625 : Rat) / 1437126168041220679907193295329644406469095945275444959631857858218407634176204430517462867970818679754246715017301200001)
def q11EdgeS005G026082P08LogP6 : Rat := ((3608712372693998964371407477079708570696969914596261201482467634221757521168204365300695893283359071394038846273481845855712890625 : Rat) / 1545232652915979516227286736860886059230264883224726203312576776715139586633129923621331995170768203362462955948262011838868095168544593561440001)
theorem q11EdgeS005G026082P08LogH6_exact : hsum (q11EdgeS005G026082P08LogY ^ 2) 6 0 = q11EdgeS005G026082P08LogH6 := by
  have hBridge1 : q11EdgeS005G026082P08LogY = N3.frac (-62581507775) (1036930120001) := by simp only [q11EdgeS005G026082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-62581507775 : Int) * (-62581507775 : Int) * (1075224073765288260240001 : Int) = (3916445115392385450625 : Int) * 1036930120001 * 1036930120001 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) = N3.frac (3916445115392385450625) (1075224073765288260240001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P08LogY ^ 2) = (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) := pow_two q11EdgeS005G026082P08LogY
  have hBridge8 : (q11EdgeS005G026082P08LogY ^ 2) = N3.frac (3916445115392385450625) (1075224073765288260240001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G026082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G026082P08LogH5_exact : hsum (q11EdgeS005G026082P08LogY ^ 2) 5 1 = q11EdgeS005G026082P08LogH5 := by
  have hBridge1 : q11EdgeS005G026082P08LogY = N3.frac (-62581507775) (1036930120001) := by simp only [q11EdgeS005G026082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-62581507775 : Int) * (-62581507775 : Int) * (1075224073765288260240001 : Int) = (3916445115392385450625 : Int) * 1036930120001 * 1036930120001 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) = N3.frac (3916445115392385450625) (1075224073765288260240001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P08LogY ^ 2) = (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) := pow_two q11EdgeS005G026082P08LogY
  have hBridge8 : (q11EdgeS005G026082P08LogY ^ 2) = N3.frac (3916445115392385450625) (1075224073765288260240001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3916445115392385450625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1075224073765288260240001 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH6)) = q11EdgeS005G026082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P08LogY ^ 2) 5 0 q11EdgeS005G026082P08LogH6 q11EdgeS005G026082P08LogH5 q11EdgeS005G026082P08LogH6_exact hBridge32
theorem q11EdgeS005G026082P08LogH4_exact : hsum (q11EdgeS005G026082P08LogY ^ 2) 4 2 = q11EdgeS005G026082P08LogH4 := by
  have hBridge1 : q11EdgeS005G026082P08LogY = N3.frac (-62581507775) (1036930120001) := by simp only [q11EdgeS005G026082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-62581507775 : Int) * (-62581507775 : Int) * (1075224073765288260240001 : Int) = (3916445115392385450625 : Int) * 1036930120001 * 1036930120001 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) = N3.frac (3916445115392385450625) (1075224073765288260240001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P08LogY ^ 2) = (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) := pow_two q11EdgeS005G026082P08LogY
  have hBridge8 : (q11EdgeS005G026082P08LogY ^ 2) = N3.frac (3916445115392385450625) (1075224073765288260240001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P08LogH4 = N3.frac (11862712817456702331695636) (106447183302763537763760099) := by simp only [q11EdgeS005G026082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11827464811418170862640011 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3916445115392385450625 : Int) * (1 : Int) * (11827464811418170862640011 : Int) = (3916445115392385450625 : Int) * 1075224073765288260240001 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH5) = N3.frac (3916445115392385450625) (11827464811418170862640011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11827464811418170862640011 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (106447183302763537763760099 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11827464811418170862640011 + (3916445115392385450625 : Int) * 9) * (106447183302763537763760099 : Int) = (11862712817456702331695636 : Int) * 9 * 11827464811418170862640011 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH5)) = N3.frac (11862712817456702331695636) (106447183302763537763760099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106447183302763537763760099 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (106447183302763537763760099 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11862712817456702331695636 : Int) * 106447183302763537763760099 = (11862712817456702331695636 : Int) * 106447183302763537763760099 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH5)) = q11EdgeS005G026082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P08LogY ^ 2) 4 1 q11EdgeS005G026082P08LogH5 q11EdgeS005G026082P08LogH4 q11EdgeS005G026082P08LogH5_exact hBridge32
theorem q11EdgeS005G026082P08LogH3_exact : hsum (q11EdgeS005G026082P08LogY ^ 2) 3 3 = q11EdgeS005G026082P08LogH3 := by
  have hBridge1 : q11EdgeS005G026082P08LogY = N3.frac (-62581507775) (1036930120001) := by simp only [q11EdgeS005G026082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-62581507775 : Int) * (-62581507775 : Int) * (1075224073765288260240001 : Int) = (3916445115392385450625 : Int) * 1036930120001 * 1036930120001 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) = N3.frac (3916445115392385450625) (1075224073765288260240001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P08LogY ^ 2) = (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) := pow_two q11EdgeS005G026082P08LogY
  have hBridge8 : (q11EdgeS005G026082P08LogY ^ 2) = N3.frac (3916445115392385450625) (1075224073765288260240001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P08LogH3 = N3.frac (114779791717322399558858275251711105190443369327599) (801182018501464480632218858217274252335845492640693) := by simp only [q11EdgeS005G026082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P08LogH4 = N3.frac (11862712817456702331695636) (106447183302763537763760099) := by simp only [q11EdgeS005G026082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (106447183302763537763760099 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (114454574071637782947459836888182036047977927520099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3916445115392385450625 : Int) * (11862712817456702331695636 : Int) * (114454574071637782947459836888182036047977927520099 : Int) = (46459663669230944485491194789867020352205972500 : Int) * 1075224073765288260240001 * 106447183302763537763760099 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH4) = N3.frac (46459663669230944485491194789867020352205972500) (114454574071637782947459836888182036047977927520099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (114454574071637782947459836888182036047977927520099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (801182018501464480632218858217274252335845492640693 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 114454574071637782947459836888182036047977927520099 + (46459663669230944485491194789867020352205972500 : Int) * 7) * (801182018501464480632218858217274252335845492640693 : Int) = (114779791717322399558858275251711105190443369327599 : Int) * 7 * 114454574071637782947459836888182036047977927520099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH4)) = N3.frac (114779791717322399558858275251711105190443369327599) (801182018501464480632218858217274252335845492640693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (801182018501464480632218858217274252335845492640693 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (801182018501464480632218858217274252335845492640693 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (114779791717322399558858275251711105190443369327599 : Int) * 801182018501464480632218858217274252335845492640693 = (114779791717322399558858275251711105190443369327599 : Int) * 801182018501464480632218858217274252335845492640693 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH4)) = q11EdgeS005G026082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P08LogY ^ 2) 3 2 q11EdgeS005G026082P08LogH4 q11EdgeS005G026082P08LogH3 q11EdgeS005G026082P08LogH4_exact hBridge32
theorem q11EdgeS005G026082P08LogH2_exact : hsum (q11EdgeS005G026082P08LogY ^ 2) 2 4 = q11EdgeS005G026082P08LogH2 := by
  have hBridge1 : q11EdgeS005G026082P08LogY = N3.frac (-62581507775) (1036930120001) := by simp only [q11EdgeS005G026082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-62581507775 : Int) * (-62581507775 : Int) * (1075224073765288260240001 : Int) = (3916445115392385450625 : Int) * 1036930120001 * 1036930120001 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) = N3.frac (3916445115392385450625) (1075224073765288260240001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P08LogY ^ 2) = (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) := pow_two q11EdgeS005G026082P08LogY
  have hBridge8 : (q11EdgeS005G026082P08LogY ^ 2) = N3.frac (3916445115392385450625) (1075224073765288260240001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P08LogH2 = N3.frac (863697837533726501869402090414272578609372807328720047710013196427760457568) (4307250968803205942023810106084957936575376135998608117646415026217194803465) := by simp only [q11EdgeS005G026082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P08LogH3 = N3.frac (114779791717322399558858275251711105190443369327599) (801182018501464480632218858217274252335845492640693) := by simp only [q11EdgeS005G026082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (801182018501464480632218858217274252335845492640693 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (861450193760641188404762021216991587315075227199721623529283005243438960693 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3916445115392385450625 : Int) * (114779791717322399558858275251711105190443369327599 : Int) * (861450193760641188404762021216991587315075227199721623529283005243438960693 : Int) = (449528754617062692928013839456198258859516025799684836146038236864299375 : Int) * 1075224073765288260240001 * 801182018501464480632218858217274252335845492640693 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH3) = N3.frac (449528754617062692928013839456198258859516025799684836146038236864299375) (861450193760641188404762021216991587315075227199721623529283005243438960693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (861450193760641188404762021216991587315075227199721623529283005243438960693 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4307250968803205942023810106084957936575376135998608117646415026217194803465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 861450193760641188404762021216991587315075227199721623529283005243438960693 + (449528754617062692928013839456198258859516025799684836146038236864299375 : Int) * 5) * (4307250968803205942023810106084957936575376135998608117646415026217194803465 : Int) = (863697837533726501869402090414272578609372807328720047710013196427760457568 : Int) * 5 * 861450193760641188404762021216991587315075227199721623529283005243438960693 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH3)) = N3.frac (863697837533726501869402090414272578609372807328720047710013196427760457568) (4307250968803205942023810106084957936575376135998608117646415026217194803465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4307250968803205942023810106084957936575376135998608117646415026217194803465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4307250968803205942023810106084957936575376135998608117646415026217194803465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (863697837533726501869402090414272578609372807328720047710013196427760457568 : Int) * 4307250968803205942023810106084957936575376135998608117646415026217194803465 = (863697837533726501869402090414272578609372807328720047710013196427760457568 : Int) * 4307250968803205942023810106084957936575376135998608117646415026217194803465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH3)) = q11EdgeS005G026082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P08LogY ^ 2) 2 3 q11EdgeS005G026082P08LogH3 q11EdgeS005G026082P08LogH2 q11EdgeS005G026082P08LogH3_exact hBridge32
theorem q11EdgeS005G026082P08LogH1_exact : hsum (q11EdgeS005G026082P08LogY ^ 2) 1 5 = q11EdgeS005G026082P08LogH1 := by
  have hBridge1 : q11EdgeS005G026082P08LogY = N3.frac (-62581507775) (1036930120001) := by simp only [q11EdgeS005G026082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-62581507775 : Int) * (-62581507775 : Int) * (1075224073765288260240001 : Int) = (3916445115392385450625 : Int) * 1036930120001 * 1036930120001 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) = N3.frac (3916445115392385450625) (1075224073765288260240001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P08LogY ^ 2) = (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) := pow_two q11EdgeS005G026082P08LogY
  have hBridge8 : (q11EdgeS005G026082P08LogY ^ 2) = N3.frac (3916445115392385450625) (1075224073765288260240001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P08LogH1 = N3.frac (309427187262467961105775877686077812651922658671358543882086186856229119031763502953339461236076231) (926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693) := by simp only [q11EdgeS005G026082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P08LogH2 = N3.frac (863697837533726501869402090414272578609372807328720047710013196427760457568) (4307250968803205942023810106084957936575376135998608117646415026217194803465) := by simp only [q11EdgeS005G026082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4307250968803205942023810106084957936575376135998608117646415026217194803465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3916445115392385450625 : Int) * (863697837533726501869402090414272578609372807328720047710013196427760457568 : Int) * (926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693 : Int) = (676525035396785854235393499409059282183930592633124262981749847632040584367472361544475174316000 : Int) * 1075224073765288260240001 * 4307250968803205942023810106084957936575376135998608117646415026217194803465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH2) = N3.frac (676525035396785854235393499409059282183930592633124262981749847632040584367472361544475174316000) (926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693 + (676525035396785854235393499409059282183930592633124262981749847632040584367472361544475174316000 : Int) * 3) * (926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693 : Int) = (309427187262467961105775877686077812651922658671358543882086186856229119031763502953339461236076231 : Int) * 3 * 926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH2)) = N3.frac (309427187262467961105775877686077812651922658671358543882086186856229119031763502953339461236076231) (926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (309427187262467961105775877686077812651922658671358543882086186856229119031763502953339461236076231 : Int) * 926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693 = (309427187262467961105775877686077812651922658671358543882086186856229119031763502953339461236076231 : Int) * 926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH2)) = q11EdgeS005G026082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P08LogY ^ 2) 1 4 q11EdgeS005G026082P08LogH2 q11EdgeS005G026082P08LogH1 q11EdgeS005G026082P08LogH2_exact hBridge32
theorem q11EdgeS005G026082P08LogH0_exact : hsum (q11EdgeS005G026082P08LogY ^ 2) 0 6 = q11EdgeS005G026082P08LogH0 := by
  have hBridge1 : q11EdgeS005G026082P08LogY = N3.frac (-62581507775) (1036930120001) := by simp only [q11EdgeS005G026082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-62581507775 : Int) * (-62581507775 : Int) * (1075224073765288260240001 : Int) = (3916445115392385450625 : Int) * 1036930120001 * 1036930120001 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) = N3.frac (3916445115392385450625) (1075224073765288260240001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P08LogY ^ 2) = (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) := pow_two q11EdgeS005G026082P08LogY
  have hBridge8 : (q11EdgeS005G026082P08LogY ^ 2) = N3.frac (3916445115392385450625) (1075224073765288260240001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P08LogH0 = N3.frac (997140289048689628771111289348960165477010104292600850583173414413900662449957043464538187195466882309206247563397518195068) (995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693) := by simp only [q11EdgeS005G026082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P08LogH1 = N3.frac (309427187262467961105775877686077812651922658671358543882086186856229119031763502953339461236076231) (926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693) := by simp only [q11EdgeS005G026082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3916445115392385450625 : Int) * (309427187262467961105775877686077812651922658671358543882086186856229119031763502953339461236076231 : Int) * (995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693 : Int) = (1211854596123697595426335685516591793926614216717493558295918668544171965847373115936419691689537239513274056407786594375 : Int) * 1075224073765288260240001 * 926251986681213525754621452560006260109216184236176258857313311025791235342188091775384958185280693 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH1) = N3.frac (1211854596123697595426335685516591793926614216717493558295918668544171965847373115936419691689537239513274056407786594375) (995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693 + (1211854596123697595426335685516591793926614216717493558295918668544171965847373115936419691689537239513274056407786594375 : Int) * 1) * (995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693 : Int) = (997140289048689628771111289348960165477010104292600850583173414413900662449957043464538187195466882309206247563397518195068 : Int) * 1 * 995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH1)) = N3.frac (997140289048689628771111289348960165477010104292600850583173414413900662449957043464538187195466882309206247563397518195068) (995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (997140289048689628771111289348960165477010104292600850583173414413900662449957043464538187195466882309206247563397518195068 : Int) * 995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693 = (997140289048689628771111289348960165477010104292600850583173414413900662449957043464538187195466882309206247563397518195068 : Int) * 995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P08LogY ^ 2) * q11EdgeS005G026082P08LogH1)) = q11EdgeS005G026082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P08LogY ^ 2) 0 5 q11EdgeS005G026082P08LogH1 q11EdgeS005G026082P08LogH0 q11EdgeS005G026082P08LogH1_exact hBridge32
theorem q11EdgeS005G026082P08LogP0_exact : (q11EdgeS005G026082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P08LogP0 := by
  have hBridge1 : q11EdgeS005G026082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G026082P08LogP1_exact : (q11EdgeS005G026082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P08LogP1 := by
  have hBridge1 : q11EdgeS005G026082P08LogP1 = N3.frac (3916445115392385450625) (1075224073765288260240001) := by simp only [q11EdgeS005G026082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P08LogY = N3.frac (-62581507775) (1036930120001) := by simp only [q11EdgeS005G026082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-62581507775 : Int) * (-62581507775 : Int) * (1075224073765288260240001 : Int) = (3916445115392385450625 : Int) * 1036930120001 * 1036930120001 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) = N3.frac (3916445115392385450625) (1075224073765288260240001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P08LogY ^ 2) = (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) := pow_two q11EdgeS005G026082P08LogY
  have hBridge10 : (q11EdgeS005G026082P08LogY ^ 2) = N3.frac (3916445115392385450625) (1075224073765288260240001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3916445115392385450625 : Int) * (1075224073765288260240001 : Int) = (3916445115392385450625 : Int) * 1 * 1075224073765288260240001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P08LogP0 * (q11EdgeS005G026082P08LogY ^ 2)) = N3.frac (3916445115392385450625) (1075224073765288260240001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3916445115392385450625 : Int) * 1075224073765288260240001 = (3916445115392385450625 : Int) * 1075224073765288260240001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P08LogP0 * (q11EdgeS005G026082P08LogY ^ 2)) = q11EdgeS005G026082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P08LogY ^ 2) 0 q11EdgeS005G026082P08LogP0 q11EdgeS005G026082P08LogP1 q11EdgeS005G026082P08LogP0_exact hBridge19
theorem q11EdgeS005G026082P08LogP2_exact : (q11EdgeS005G026082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P08LogP2 := by
  have hBridge1 : q11EdgeS005G026082P08LogP2 = N3.frac (15338542341880875387748676235612184312890625) (1156106808804422049974341786749313495434120480001) := by simp only [q11EdgeS005G026082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P08LogP1 = N3.frac (3916445115392385450625) (1075224073765288260240001) := by simp only [q11EdgeS005G026082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P08LogY = N3.frac (-62581507775) (1036930120001) := by simp only [q11EdgeS005G026082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-62581507775 : Int) * (-62581507775 : Int) * (1075224073765288260240001 : Int) = (3916445115392385450625 : Int) * 1036930120001 * 1036930120001 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) = N3.frac (3916445115392385450625) (1075224073765288260240001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P08LogY ^ 2) = (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) := pow_two q11EdgeS005G026082P08LogY
  have hBridge10 : (q11EdgeS005G026082P08LogY ^ 2) = N3.frac (3916445115392385450625) (1075224073765288260240001) := hBridge9.trans hBridge8
  have hInt11 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1156106808804422049974341786749313495434120480001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3916445115392385450625 : Int) * (3916445115392385450625 : Int) * (1156106808804422049974341786749313495434120480001 : Int) = (15338542341880875387748676235612184312890625 : Int) * 1075224073765288260240001 * 1075224073765288260240001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P08LogP1 * (q11EdgeS005G026082P08LogY ^ 2)) = N3.frac (15338542341880875387748676235612184312890625) (1156106808804422049974341786749313495434120480001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1156106808804422049974341786749313495434120480001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1156106808804422049974341786749313495434120480001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (15338542341880875387748676235612184312890625 : Int) * 1156106808804422049974341786749313495434120480001 = (15338542341880875387748676235612184312890625 : Int) * 1156106808804422049974341786749313495434120480001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P08LogP1 * (q11EdgeS005G026082P08LogY ^ 2)) = q11EdgeS005G026082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P08LogY ^ 2) 1 q11EdgeS005G026082P08LogP1 q11EdgeS005G026082P08LogP2 q11EdgeS005G026082P08LogP1_exact hBridge19
theorem q11EdgeS005G026082P08LogP3_exact : (q11EdgeS005G026082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P08LogP3 := by
  have hBridge1 : q11EdgeS005G026082P08LogP3 = N3.frac (60072559232098635173021603989771164215658035424901018886962890625) (1243073872670477905345976942593061453557107109956308259061014437580720001) := by simp only [q11EdgeS005G026082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P08LogP2 = N3.frac (15338542341880875387748676235612184312890625) (1156106808804422049974341786749313495434120480001) := by simp only [q11EdgeS005G026082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P08LogY = N3.frac (-62581507775) (1036930120001) := by simp only [q11EdgeS005G026082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-62581507775 : Int) * (-62581507775 : Int) * (1075224073765288260240001 : Int) = (3916445115392385450625 : Int) * 1036930120001 * 1036930120001 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) = N3.frac (3916445115392385450625) (1075224073765288260240001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P08LogY ^ 2) = (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) := pow_two q11EdgeS005G026082P08LogY
  have hBridge10 : (q11EdgeS005G026082P08LogY ^ 2) = N3.frac (3916445115392385450625) (1075224073765288260240001) := hBridge9.trans hBridge8
  have hInt11 : (1156106808804422049974341786749313495434120480001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1243073872670477905345976942593061453557107109956308259061014437580720001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (15338542341880875387748676235612184312890625 : Int) * (3916445115392385450625 : Int) * (1243073872670477905345976942593061453557107109956308259061014437580720001 : Int) = (60072559232098635173021603989771164215658035424901018886962890625 : Int) * 1156106808804422049974341786749313495434120480001 * 1075224073765288260240001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P08LogP2 * (q11EdgeS005G026082P08LogY ^ 2)) = N3.frac (60072559232098635173021603989771164215658035424901018886962890625) (1243073872670477905345976942593061453557107109956308259061014437580720001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1243073872670477905345976942593061453557107109956308259061014437580720001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1243073872670477905345976942593061453557107109956308259061014437580720001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (60072559232098635173021603989771164215658035424901018886962890625 : Int) * 1243073872670477905345976942593061453557107109956308259061014437580720001 = (60072559232098635173021603989771164215658035424901018886962890625 : Int) * 1243073872670477905345976942593061453557107109956308259061014437580720001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P08LogP2 * (q11EdgeS005G026082P08LogY ^ 2)) = q11EdgeS005G026082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P08LogY ^ 2) 2 q11EdgeS005G026082P08LogP2 q11EdgeS005G026082P08LogP3 q11EdgeS005G026082P08LogP2_exact hBridge19
theorem q11EdgeS005G026082P08LogP4_exact : (q11EdgeS005G026082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P08LogP4 := by
  have hBridge1 : q11EdgeS005G026082P08LogP4 = N3.frac (235270881173672449146031667662017342984663375511742397689470549816543116650543212890625) (1336582953363944481608400364444453477791076744929547271078374186184402937001714418146298640960001) := by simp only [q11EdgeS005G026082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P08LogP3 = N3.frac (60072559232098635173021603989771164215658035424901018886962890625) (1243073872670477905345976942593061453557107109956308259061014437580720001) := by simp only [q11EdgeS005G026082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P08LogY = N3.frac (-62581507775) (1036930120001) := by simp only [q11EdgeS005G026082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-62581507775 : Int) * (-62581507775 : Int) * (1075224073765288260240001 : Int) = (3916445115392385450625 : Int) * 1036930120001 * 1036930120001 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) = N3.frac (3916445115392385450625) (1075224073765288260240001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P08LogY ^ 2) = (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) := pow_two q11EdgeS005G026082P08LogY
  have hBridge10 : (q11EdgeS005G026082P08LogY ^ 2) = N3.frac (3916445115392385450625) (1075224073765288260240001) := hBridge9.trans hBridge8
  have hInt11 : (1243073872670477905345976942593061453557107109956308259061014437580720001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1336582953363944481608400364444453477791076744929547271078374186184402937001714418146298640960001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (60072559232098635173021603989771164215658035424901018886962890625 : Int) * (3916445115392385450625 : Int) * (1336582953363944481608400364444453477791076744929547271078374186184402937001714418146298640960001 : Int) = (235270881173672449146031667662017342984663375511742397689470549816543116650543212890625 : Int) * 1243073872670477905345976942593061453557107109956308259061014437580720001 * 1075224073765288260240001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P08LogP3 * (q11EdgeS005G026082P08LogY ^ 2)) = N3.frac (235270881173672449146031667662017342984663375511742397689470549816543116650543212890625) (1336582953363944481608400364444453477791076744929547271078374186184402937001714418146298640960001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1336582953363944481608400364444453477791076744929547271078374186184402937001714418146298640960001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1336582953363944481608400364444453477791076744929547271078374186184402937001714418146298640960001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (235270881173672449146031667662017342984663375511742397689470549816543116650543212890625 : Int) * 1336582953363944481608400364444453477791076744929547271078374186184402937001714418146298640960001 = (235270881173672449146031667662017342984663375511742397689470549816543116650543212890625 : Int) * 1336582953363944481608400364444453477791076744929547271078374186184402937001714418146298640960001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P08LogP3 * (q11EdgeS005G026082P08LogY ^ 2)) = q11EdgeS005G026082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P08LogY ^ 2) 3 q11EdgeS005G026082P08LogP3 q11EdgeS005G026082P08LogP4 q11EdgeS005G026082P08LogP3_exact hBridge19
theorem q11EdgeS005G026082P08LogP5_exact : (q11EdgeS005G026082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P08LogP5 := by
  have hBridge1 : q11EdgeS005G026082P08LogP5 = N3.frac (921425493366691800796333939294524326323645312265976459633422852461665295900325910128558649787998199462890625) (1437126168041220679907193295329644406469095945275444959631857858218407634176204430517462867970818679754246715017301200001) := by simp only [q11EdgeS005G026082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P08LogP4 = N3.frac (235270881173672449146031667662017342984663375511742397689470549816543116650543212890625) (1336582953363944481608400364444453477791076744929547271078374186184402937001714418146298640960001) := by simp only [q11EdgeS005G026082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P08LogY = N3.frac (-62581507775) (1036930120001) := by simp only [q11EdgeS005G026082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-62581507775 : Int) * (-62581507775 : Int) * (1075224073765288260240001 : Int) = (3916445115392385450625 : Int) * 1036930120001 * 1036930120001 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) = N3.frac (3916445115392385450625) (1075224073765288260240001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P08LogY ^ 2) = (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) := pow_two q11EdgeS005G026082P08LogY
  have hBridge10 : (q11EdgeS005G026082P08LogY ^ 2) = N3.frac (3916445115392385450625) (1075224073765288260240001) := hBridge9.trans hBridge8
  have hInt11 : (1336582953363944481608400364444453477791076744929547271078374186184402937001714418146298640960001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1437126168041220679907193295329644406469095945275444959631857858218407634176204430517462867970818679754246715017301200001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (235270881173672449146031667662017342984663375511742397689470549816543116650543212890625 : Int) * (3916445115392385450625 : Int) * (1437126168041220679907193295329644406469095945275444959631857858218407634176204430517462867970818679754246715017301200001 : Int) = (921425493366691800796333939294524326323645312265976459633422852461665295900325910128558649787998199462890625 : Int) * 1336582953363944481608400364444453477791076744929547271078374186184402937001714418146298640960001 * 1075224073765288260240001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P08LogP4 * (q11EdgeS005G026082P08LogY ^ 2)) = N3.frac (921425493366691800796333939294524326323645312265976459633422852461665295900325910128558649787998199462890625) (1437126168041220679907193295329644406469095945275444959631857858218407634176204430517462867970818679754246715017301200001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1437126168041220679907193295329644406469095945275444959631857858218407634176204430517462867970818679754246715017301200001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1437126168041220679907193295329644406469095945275444959631857858218407634176204430517462867970818679754246715017301200001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (921425493366691800796333939294524326323645312265976459633422852461665295900325910128558649787998199462890625 : Int) * 1437126168041220679907193295329644406469095945275444959631857858218407634176204430517462867970818679754246715017301200001 = (921425493366691800796333939294524326323645312265976459633422852461665295900325910128558649787998199462890625 : Int) * 1437126168041220679907193295329644406469095945275444959631857858218407634176204430517462867970818679754246715017301200001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P08LogP4 * (q11EdgeS005G026082P08LogY ^ 2)) = q11EdgeS005G026082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P08LogY ^ 2) 4 q11EdgeS005G026082P08LogP4 q11EdgeS005G026082P08LogP5 q11EdgeS005G026082P08LogP4_exact hBridge19
theorem q11EdgeS005G026082P08LogP6_exact : (q11EdgeS005G026082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P08LogP6 := by
  have hBridge1 : q11EdgeS005G026082P08LogP6 = N3.frac (3608712372693998964371407477079708570696969914596261201482467634221757521168204365300695893283359071394038846273481845855712890625) (1545232652915979516227286736860886059230264883224726203312576776715139586633129923621331995170768203362462955948262011838868095168544593561440001) := by simp only [q11EdgeS005G026082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P08LogP5 = N3.frac (921425493366691800796333939294524326323645312265976459633422852461665295900325910128558649787998199462890625) (1437126168041220679907193295329644406469095945275444959631857858218407634176204430517462867970818679754246715017301200001) := by simp only [q11EdgeS005G026082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P08LogY = N3.frac (-62581507775) (1036930120001) := by simp only [q11EdgeS005G026082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-62581507775 : Int) * (-62581507775 : Int) * (1075224073765288260240001 : Int) = (3916445115392385450625 : Int) * 1036930120001 * 1036930120001 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) = N3.frac (3916445115392385450625) (1075224073765288260240001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P08LogY ^ 2) = (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) := pow_two q11EdgeS005G026082P08LogY
  have hBridge10 : (q11EdgeS005G026082P08LogY ^ 2) = N3.frac (3916445115392385450625) (1075224073765288260240001) := hBridge9.trans hBridge8
  have hInt11 : (1437126168041220679907193295329644406469095945275444959631857858218407634176204430517462867970818679754246715017301200001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1545232652915979516227286736860886059230264883224726203312576776715139586633129923621331995170768203362462955948262011838868095168544593561440001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (921425493366691800796333939294524326323645312265976459633422852461665295900325910128558649787998199462890625 : Int) * (3916445115392385450625 : Int) * (1545232652915979516227286736860886059230264883224726203312576776715139586633129923621331995170768203362462955948262011838868095168544593561440001 : Int) = (3608712372693998964371407477079708570696969914596261201482467634221757521168204365300695893283359071394038846273481845855712890625 : Int) * 1437126168041220679907193295329644406469095945275444959631857858218407634176204430517462867970818679754246715017301200001 * 1075224073765288260240001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P08LogP5 * (q11EdgeS005G026082P08LogY ^ 2)) = N3.frac (3608712372693998964371407477079708570696969914596261201482467634221757521168204365300695893283359071394038846273481845855712890625) (1545232652915979516227286736860886059230264883224726203312576776715139586633129923621331995170768203362462955948262011838868095168544593561440001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1545232652915979516227286736860886059230264883224726203312576776715139586633129923621331995170768203362462955948262011838868095168544593561440001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1545232652915979516227286736860886059230264883224726203312576776715139586633129923621331995170768203362462955948262011838868095168544593561440001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3608712372693998964371407477079708570696969914596261201482467634221757521168204365300695893283359071394038846273481845855712890625 : Int) * 1545232652915979516227286736860886059230264883224726203312576776715139586633129923621331995170768203362462955948262011838868095168544593561440001 = (3608712372693998964371407477079708570696969914596261201482467634221757521168204365300695893283359071394038846273481845855712890625 : Int) * 1545232652915979516227286736860886059230264883224726203312576776715139586633129923621331995170768203362462955948262011838868095168544593561440001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P08LogP5 * (q11EdgeS005G026082P08LogY ^ 2)) = q11EdgeS005G026082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P08LogY ^ 2) 5 q11EdgeS005G026082P08LogP5 q11EdgeS005G026082P08LogP6 q11EdgeS005G026082P08LogP5_exact hBridge19
def q11EdgeS005G026082P08LogPositive : QI := ⟨((157311238783 : Rat) / 274877906944), ((314622477567 : Rat) / 549755813888)⟩
theorem q11EdgeS005G026082P08LogPositive_exact : logPos q11EdgeS005G026082P08LogArgument q11EdgeS005G026082P08LogK = q11EdgeS005G026082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G026082P08LogArgument q11EdgeS005G026082P08LogK q11EdgeS005G026082P08LogDown q11EdgeS005G026082P08LogUp q11EdgeS005G026082P08LogY q11EdgeS005G026082P08LogH0 q11EdgeS005G026082P08LogP6 q11EdgeS005G026082P08LogPositive
    q11EdgeS005G026082P08LogDown_exact q11EdgeS005G026082P08LogUp_exact q11EdgeS005G026082P08LogY_exact q11EdgeS005G026082P08LogH0_exact q11EdgeS005G026082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P08LogDown = N3.frac (487174306113) (549755813888) := by simp only [q11EdgeS005G026082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P08LogUp = N3.frac (974348612227) (1099511627776) := by simp only [q11EdgeS005G026082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P08LogY = N3.frac (-62581507775) (1036930120001) := by simp only [q11EdgeS005G026082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G026082P08LogH0 = N3.frac (997140289048689628771111289348960165477010104292600850583173414413900662449957043464538187195466882309206247563397518195068) (995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693) := by simp only [q11EdgeS005G026082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P08LogP6 = N3.frac (3608712372693998964371407477079708570696969914596261201482467634221757521168204365300695893283359071394038846273481845855712890625) (1545232652915979516227286736860886059230264883224726203312576776715139586633129923621331995170768203362462955948262011838868095168544593561440001) := by simp only [q11EdgeS005G026082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (487174306113 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G026082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1036930120001 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-62581507775 : Int) * 1 < (0 : Int) * 1036930120001 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G026082P08LogY) = N3.frac (62581507775) (1036930120001) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-62581507775) (1036930120001))
  have hInt18 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1032708191049307253756367306015604669426092048908087621995884948005556872616212055058220182280252544643901920726829376200981374304760693 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-62581507775 : Int) * (997140289048689628771111289348960165477010104292600850583173414413900662449957043464538187195466882309206247563397518195068 : Int) * (1032708191049307253756367306015604669426092048908087621995884948005556872616212055058220182280252544643901920726829376200981374304760693 : Int) = (-62402542751866317356501164849782225283964794425540961005742480318316821375189637263992009498757516139988600735967336590340352008653700 : Int) * 1036930120001 * 995928434452565931175684953663443573683083490075883357024877495745356490484109670348601767503777345069692973506989731600693 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogH0) = N3.frac (-62402542751866317356501164849782225283964794425540961005742480318316821375189637263992009498757516139988600735967336590340352008653700) (1032708191049307253756367306015604669426092048908087621995884948005556872616212055058220182280252544643901920726829376200981374304760693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1032708191049307253756367306015604669426092048908087621995884948005556872616212055058220182280252544643901920726829376200981374304760693 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1032708191049307253756367306015604669426092048908087621995884948005556872616212055058220182280252544643901920726829376200981374304760693 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-62402542751866317356501164849782225283964794425540961005742480318316821375189637263992009498757516139988600735967336590340352008653700 : Int) * (1032708191049307253756367306015604669426092048908087621995884948005556872616212055058220182280252544643901920726829376200981374304760693 : Int) = (-124805085503732634713002329699564450567929588851081922011484960636633642750379274527984018997515032279977201471934673180680704017307400 : Int) * 1 * 1032708191049307253756367306015604669426092048908087621995884948005556872616212055058220182280252544643901920726829376200981374304760693 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogH0)) = N3.frac (-124805085503732634713002329699564450567929588851081922011484960636633642750379274527984018997515032279977201471934673180680704017307400) (1032708191049307253756367306015604669426092048908087621995884948005556872616212055058220182280252544643901920726829376200981374304760693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1545232652915979516227286736860886059230264883224726203312576776715139586633129923621331995170768203362462955948262011838868095168544593561440001 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1602298280217630222332018362843794291440826559053231593851279360791755474160956947262891750235885425599993884610348504683467176599129233722183752203291560001 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (62581507775 : Int) * (3608712372693998964371407477079708570696969914596261201482467634221757521168204365300695893283359071394038846273481845855712890625 : Int) * (1602298280217630222332018362843794291440826559053231593851279360791755474160956947262891750235885425599993884610348504683467176599129233722183752203291560001 : Int) = (225838661409488193884651185014556916211806559879247006366505889777234774385152708569854440258423106004562822146715933912740647792816162109375 : Int) * 1036930120001 * 1545232652915979516227286736860886059230264883224726203312576776715139586633129923621331995170768203362462955948262011838868095168544593561440001 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G026082P08LogY) * q11EdgeS005G026082P08LogP6) = N3.frac (225838661409488193884651185014556916211806559879247006366505889777234774385152708569854440258423106004562822146715933912740647792816162109375) (1602298280217630222332018362843794291440826559053231593851279360791755474160956947262891750235885425599993884610348504683467176599129233722183752203291560001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1036930120001 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-62581507775 : Int) * (-62581507775 : Int) * (1075224073765288260240001 : Int) = (3916445115392385450625 : Int) * 1036930120001 * 1036930120001 := by decide +kernel
  have hBridge37 : (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) = N3.frac (3916445115392385450625) (1075224073765288260240001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G026082P08LogY ^ 2) = (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogY) := pow_two q11EdgeS005G026082P08LogY
  have hBridge39 : (q11EdgeS005G026082P08LogY ^ 2) = N3.frac (3916445115392385450625) (1075224073765288260240001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1075224073765288260240001 - (3916445115392385450625 : Int) * 1) * (1075224073765288260240001 : Int) = (1071307628649895874789376 : Int) * 1 * 1075224073765288260240001 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G026082P08LogY ^ 2)) = N3.frac (1071307628649895874789376) (1075224073765288260240001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1602298280217630222332018362843794291440826559053231593851279360791755474160956947262891750235885425599993884610348504683467176599129233722183752203291560001 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1075224073765288260240001 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1596461996017831137502267711827705116216181597480387391629199592169125990490204773956539000505163229818938421945502027706290364573285112128435310622331109376 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1071307628649895874789376 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (225838661409488193884651185014556916211806559879247006366505889777234774385152708569854440258423106004562822146715933912740647792816162109375 : Int) * 1075224073765288260240001 * (1596461996017831137502267711827705116216181597480387391629199592169125990490204773956539000505163229818938421945502027706290364573285112128435310622331109376 : Int) = (225838661409488193884651185014556916211806559879247006366505889777234774385152708569854440258423106004562822146715933912740647792816162109375 : Int) * 1602298280217630222332018362843794291440826559053231593851279360791755474160956947262891750235885425599993884610348504683467176599129233722183752203291560001 * (1071307628649895874789376 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G026082P08LogY) * q11EdgeS005G026082P08LogP6) / ((1 : Rat) - (q11EdgeS005G026082P08LogY ^ 2))) = N3.frac (225838661409488193884651185014556916211806559879247006366505889777234774385152708569854440258423106004562822146715933912740647792816162109375) (1596461996017831137502267711827705116216181597480387391629199592169125990490204773956539000505163229818938421945502027706290364573285112128435310622331109376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1596461996017831137502267711827705116216181597480387391629199592169125990490204773956539000505163229818938421945502027706290364573285112128435310622331109376 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (798230998008915568751133855913852558108090798740193695814599796084562995245102386978269500252581614909469210972751013853145182286642556064217655311165554688 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (225838661409488193884651185014556916211806559879247006366505889777234774385152708569854440258423106004562822146715933912740647792816162109375 : Int) * (798230998008915568751133855913852558108090798740193695814599796084562995245102386978269500252581614909469210972751013853145182286642556064217655311165554688 : Int) = (225838661409488193884651185014556916211806559879247006366505889777234774385152708569854440258423106004562822146715933912740647792816162109375 : Int) * 1 * 1596461996017831137502267711827705116216181597480387391629199592169125990490204773956539000505163229818938421945502027706290364573285112128435310622331109376 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G026082P08LogY) * q11EdgeS005G026082P08LogP6) / ((1 : Rat) - (q11EdgeS005G026082P08LogY ^ 2)))) = N3.frac (225838661409488193884651185014556916211806559879247006366505889777234774385152708569854440258423106004562822146715933912740647792816162109375) (798230998008915568751133855913852558108090798740193695814599796084562995245102386978269500252581614909469210972751013853145182286642556064217655311165554688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G026082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G026082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G026082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G026082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((974348612227 : Int) * 549755813888 - (487174306113 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G026082P08LogUp - q11EdgeS005G026082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (974348612226 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (487174306113 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (974348612226 : Int) = (1 : Int) * 1099511627776 * (487174306113 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082P08LogUp - q11EdgeS005G026082P08LogDown) / q11EdgeS005G026082P08LogDown) = N3.frac (1) (974348612226) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1032708191049307253756367306015604669426092048908087621995884948005556872616212055058220182280252544643901920726829376200981374304760693 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (798230998008915568751133855913852558108090798740193695814599796084562995245102386978269500252581614909469210972751013853145182286642556064217655311165554688 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (5587616986062408981257936991396967906756635591181355870702198572591940966715716708847886501768071304366284476809257096972016276006497892449523587178158882816 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-124805085503732634713002329699564450567929588851081922011484960636633642750379274527984018997515032279977201471934673180680704017307400 : Int) * 798230998008915568751133855913852558108090798740193695814599796084562995245102386978269500252581614909469210972751013853145182286642556064217655311165554688 - (225838661409488193884651185014556916211806559879247006366505889777234774385152708569854440258423106004562822146715933912740647792816162109375 : Int) * 1032708191049307253756367306015604669426092048908087621995884948005556872616212055058220182280252544643901920726829376200981374304760693) * (5587616986062408981257936991396967906756635591181355870702198572591940966715716708847886501768071304366284476809257096972016276006497892449523587178158882816 : Int) = (-675275960578038471083701465723610650408787140954805418767886178049604452008131403549987361951324983023659366107665594908778333743478865294552303571890554425 : Int) * 1032708191049307253756367306015604669426092048908087621995884948005556872616212055058220182280252544643901920726829376200981374304760693 * 798230998008915568751133855913852558108090798740193695814599796084562995245102386978269500252581614909469210972751013853145182286642556064217655311165554688 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082P08LogY) * q11EdgeS005G026082P08LogP6) / ((1 : Rat) - (q11EdgeS005G026082P08LogY ^ 2))))) = N3.frac (-675275960578038471083701465723610650408787140954805418767886178049604452008131403549987361951324983023659366107665594908778333743478865294552303571890554425) (5587616986062408981257936991396967906756635591181355870702198572591940966715716708847886501768071304366284476809257096972016276006497892449523587178158882816) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G026082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5587616986062408981257936991396967906756635591181355870702198572591940966715716708847886501768071304366284476809257096972016276006497892449523587178158882816 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2664383404761509409550636764238819077852552219000509200430964742942781909330232958244269610294376041587011564640644596563346994403122850632440370167808000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-675275960578038471083701465723610650408787140954805418767886178049604452008131403549987361951324983023659366107665594908778333743478865294552303571890554425 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5587616986062408981257936991396967906756635591181355870702198572591940966715716708847886501768071304366284476809257096972016276006497892449523587178158882816) * (2664383404761509409550636764238819077852552219000509200430964742942781909330232958244269610294376041587011564640644596563346994403122850632440370167808000000000000000000000 : Int) = (1524813174896230478499560826284292791960212243549655624679444509470203754706149871423261788617146188953291325647899772749883991688931292529867553097887661870753673755069811 : Int) * 5587616986062408981257936991396967906756635591181355870702198572591940966715716708847886501768071304366284476809257096972016276006497892449523587178158882816 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082P08LogY) * q11EdgeS005G026082P08LogP6) / ((1 : Rat) - (q11EdgeS005G026082P08LogY ^ 2))))) + ((q11EdgeS005G026082P08LogK : Rat) * L2.lo)) = N3.frac (1524813174896230478499560826284292791960212243549655624679444509470203754706149871423261788617146188953291325647899772749883991688931292529867553097887661870753673755069811) (2664383404761509409550636764238819077852552219000509200430964742942781909330232958244269610294376041587011564640644596563346994403122850632440370167808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1032708191049307253756367306015604669426092048908087621995884948005556872616212055058220182280252544643901920726829376200981374304760693 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (798230998008915568751133855913852558108090798740193695814599796084562995245102386978269500252581614909469210972751013853145182286642556064217655311165554688 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (5587616986062408981257936991396967906756635591181355870702198572591940966715716708847886501768071304366284476809257096972016276006497892449523587178158882816 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-124805085503732634713002329699564450567929588851081922011484960636633642750379274527984018997515032279977201471934673180680704017307400 : Int) * 798230998008915568751133855913852558108090798740193695814599796084562995245102386978269500252581614909469210972751013853145182286642556064217655311165554688 + (225838661409488193884651185014556916211806559879247006366505889777234774385152708569854440258423106004562822146715933912740647792816162109375 : Int) * 1032708191049307253756367306015604669426092048908087621995884948005556872616212055058220182280252544643901920726829376200981374304760693) * (5587616986062408981257936991396967906756635591181355870702198572591940966715716708847886501768071304366284476809257096972016276006497892449523587178158882816 : Int) = (-675275960578035309342441732888896265292196937157978453476047868591515320925674522263145969813405005061495748184181531029268279720404086925483204145621023175 : Int) * 1032708191049307253756367306015604669426092048908087621995884948005556872616212055058220182280252544643901920726829376200981374304760693 * 798230998008915568751133855913852558108090798740193695814599796084562995245102386978269500252581614909469210972751013853145182286642556064217655311165554688 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P08LogY) * q11EdgeS005G026082P08LogP6) / ((1 : Rat) - (q11EdgeS005G026082P08LogY ^ 2))))) = N3.frac (-675275960578035309342441732888896265292196937157978453476047868591515320925674522263145969813405005061495748184181531029268279720404086925483204145621023175) (5587616986062408981257936991396967906756635591181355870702198572591940966715716708847886501768071304366284476809257096972016276006497892449523587178158882816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5587616986062408981257936991396967906756635591181355870702198572591940966715716708847886501768071304366284476809257096972016276006497892449523587178158882816 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (974348612226 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1862538995354136327085978997132322635585545197060451956900732857530646988905238902949295500589357101455428158936419032324005425335499297483174529059386294272 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-675275960578035309342441732888896265292196937157978453476047868591515320925674522263145969813405005061495748184181531029268279720404086925483204145621023175 : Int) * 974348612226 + (1 : Int) * 5587616986062408981257936991396967906756635591181355870702198572591940966715716708847886501768071304366284476809257096972016276006497892449523587178158882816) * (1862538995354136327085978997132322635585545197060451956900732857530646988905238902949295500589357101455428158936419032324005425335499297483174529059386294272 : Int) = (-225091986857433529605463351683411839765476815067916068922283056492336870542303616913130146172845005378969330359741010829401801858885275261709073149775068653 : Int) * 5587616986062408981257936991396967906756635591181355870702198572591940966715716708847886501768071304366284476809257096972016276006497892449523587178158882816 * 974348612226 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P08LogY) * q11EdgeS005G026082P08LogP6) / ((1 : Rat) - (q11EdgeS005G026082P08LogY ^ 2))))) + ((q11EdgeS005G026082P08LogUp - q11EdgeS005G026082P08LogDown) / q11EdgeS005G026082P08LogDown)) = N3.frac (-225091986857433529605463351683411839765476815067916068922283056492336870542303616913130146172845005378969330359741010829401801858885275261709073149775068653) (1862538995354136327085978997132322635585545197060451956900732857530646988905238902949295500589357101455428158936419032324005425335499297483174529059386294272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G026082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1862538995354136327085978997132322635585545197060451956900732857530646988905238902949295500589357101455428158936419032324005425335499297483174529059386294272 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (888127801587169803183545588079606359284184073000169733476988247647593969776744319414756536764792013862337188213548198854448998134374283544146790055936000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-225091986857433529605463351683411839765476815067916068922283056492336870542303616913130146172845005378969330359741010829401801858885275261709073149775068653 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1862538995354136327085978997132322635585545197060451956900732857530646988905238902949295500589357101455428158936419032324005425335499297483174529059386294272) * (888127801587169803183545588079606359284184073000169733476988247647593969776744319414756536764792013862337188213548198854448998134374283544146790055936000000000000000000000 : Int) = (508271058299655504658891362130354998483428583101765564682569512699164063269525268322344648189788031268337896934406747491662331514685620402970933773185913121863100053464623 : Int) * 1862538995354136327085978997132322635585545197060451956900732857530646988905238902949295500589357101455428158936419032324005425335499297483174529059386294272 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P08LogY) * q11EdgeS005G026082P08LogP6) / ((1 : Rat) - (q11EdgeS005G026082P08LogY ^ 2))))) + ((q11EdgeS005G026082P08LogUp - q11EdgeS005G026082P08LogDown) / q11EdgeS005G026082P08LogDown)) + ((q11EdgeS005G026082P08LogK : Rat) * L2.hi)) = N3.frac (508271058299655504658891362130354998483428583101765564682569512699164063269525268322344648189788031268337896934406747491662331514685620402970933773185913121863100053464623) (888127801587169803183545588079606359284184073000169733476988247647593969776744319414756536764792013862337188213548198854448998134374283544146790055936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2664383404761509409550636764238819077852552219000509200430964742942781909330232958244269610294376041587011564640644596563346994403122850632440370167808000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (629244955132 : Int) * 2664383404761509409550636764238819077852552219000509200430964742942781909330232958244269610294376041587011564640644596563346994403122850632440370167808000000000000000000000 ≤ (1524813174896230478499560826284292791960212243549655624679444509470203754706149871423261788617146188953291325647899772749883991688931292529867553097887661870753673755069811 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1524813174896230478499560826284292791960212243549655624679444509470203754706149871423261788617146188953291325647899772749883991688931292529867553097887661870753673755069811 : Int) * 1099511627776 < ((629244955132 : Int)+1) * 2664383404761509409550636764238819077852552219000509200430964742942781909330232958244269610294376041587011564640644596563346994403122850632440370167808000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082P08LogY) * q11EdgeS005G026082P08LogP6) / ((1 : Rat) - (q11EdgeS005G026082P08LogY ^ 2))))) + ((q11EdgeS005G026082P08LogK : Rat) * L2.lo))) = N3.frac (629244955132) 1099511627776 := root129_rdn_cert (629244955132 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (888127801587169803183545588079606359284184073000169733476988247647593969776744319414756536764792013862337188213548198854448998134374283544146790055936000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((629244955134 : Int)-1) * 888127801587169803183545588079606359284184073000169733476988247647593969776744319414756536764792013862337188213548198854448998134374283544146790055936000000000000000000000 < (508271058299655504658891362130354998483428583101765564682569512699164063269525268322344648189788031268337896934406747491662331514685620402970933773185913121863100053464623 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (508271058299655504658891362130354998483428583101765564682569512699164063269525268322344648189788031268337896934406747491662331514685620402970933773185913121863100053464623 : Int) * 1099511627776 ≤ (629244955134 : Int) * 888127801587169803183545588079606359284184073000169733476988247647593969776744319414756536764792013862337188213548198854448998134374283544146790055936000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P08LogY) * q11EdgeS005G026082P08LogP6) / ((1 : Rat) - (q11EdgeS005G026082P08LogY ^ 2))))) + ((q11EdgeS005G026082P08LogUp - q11EdgeS005G026082P08LogDown) / q11EdgeS005G026082P08LogDown)) + ((q11EdgeS005G026082P08LogK : Rat) * L2.hi))) = N3.frac (629244955134) 1099511627776 := root129_rup_cert (629244955134 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G026082P08LogPositive.lo = N3.frac (157311238783) (274877906944) := by simp only [q11EdgeS005G026082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G026082P08LogPositive.hi = N3.frac (314622477567) (549755813888) := by simp only [q11EdgeS005G026082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (629244955132 : Int) * 274877906944 = (157311238783 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082P08LogY) * q11EdgeS005G026082P08LogP6) / ((1 : Rat) - (q11EdgeS005G026082P08LogY ^ 2))))) + ((q11EdgeS005G026082P08LogK : Rat) * L2.lo))) = q11EdgeS005G026082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (629244955134 : Int) * 549755813888 = (314622477567 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G026082P08LogY * q11EdgeS005G026082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082P08LogY) * q11EdgeS005G026082P08LogP6) / ((1 : Rat) - (q11EdgeS005G026082P08LogY ^ 2))))) + ((q11EdgeS005G026082P08LogUp - q11EdgeS005G026082P08LogDown) / q11EdgeS005G026082P08LogDown)) + ((q11EdgeS005G026082P08LogK : Rat) * L2.hi))) = q11EdgeS005G026082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G026082P08LogValue : QI := ⟨((157311238783 : Rat) / 274877906944), ((314622477567 : Rat) / 549755813888)⟩
theorem q11EdgeS005G026082P08LogValue_exact : logI q11EdgeS005G026082P08LogArgument = q11EdgeS005G026082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G026082P08LogArgument q11EdgeS005G026082P08LogK q11EdgeS005G026082P08LogPositive q11EdgeS005G026082P08LogValue q11EdgeS005G026082P08LogK_exact q11EdgeS005G026082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P08LogArgument = N3.frac (247271094641775542618303135089246919088479921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 139517540416232055270338490418914648025000000 < (247271094641775542618303135089246919088479921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G026082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P08LogPositive.lo = N3.frac (157311238783) (274877906944) := by simp only [q11EdgeS005G026082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G026082P08LogPositive.hi = N3.frac (314622477567) (549755813888) := by simp only [q11EdgeS005G026082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G026082P08LogValue.lo = N3.frac (157311238783) (274877906944) := by simp only [q11EdgeS005G026082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G026082P08LogValue.hi = N3.frac (314622477567) (549755813888) := by simp only [q11EdgeS005G026082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (157311238783 : Int) * 274877906944 = (157311238783 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082P08LogPositive.lo = q11EdgeS005G026082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (314622477567 : Int) * 549755813888 = (314622477567 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G026082P08LogPositive.hi = q11EdgeS005G026082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G026082P08AtanMagnitude : Rat := ((13343068416656902607161 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082P08AtanReduced : Rat := ((8320674243725000000000 : Rat) / 13343068416656902607161)
def q11EdgeS005G026082P08AtanRatio : Rat := ((3298280070793097392839 : Rat) / 35006811077038805214322)
def q11EdgeS005G026082P08AtanDown : Rat := ((103594048641 : Rat) / 1099511627776)
def q11EdgeS005G026082P08AtanUp : Rat := ((51797024321 : Rat) / 549755813888)
def q11EdgeS005G026082P08AtanIndex : Nat := 2
theorem q11EdgeS005G026082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G026082P08AtanArgument = q11EdgeS005G026082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G026082P08AtanArgument = N3.frac (-13343068416656902607161) (8320674243725000000000) := by simp only [q11EdgeS005G026082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-13343068416656902607161 : Int) * 1 < (0 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G026082P08AtanArgument) = N3.frac (13343068416656902607161) (8320674243725000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-13343068416656902607161) (8320674243725000000000))
  have hBridge8 : q11EdgeS005G026082P08AtanMagnitude = N3.frac (13343068416656902607161) (8320674243725000000000) := by simp only [q11EdgeS005G026082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (13343068416656902607161 : Int) * 8320674243725000000000 = (13343068416656902607161 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G026082P08AtanArgument) = q11EdgeS005G026082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G026082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082P08AtanMagnitude = q11EdgeS005G026082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G026082P08AtanMagnitude = N3.frac (13343068416656902607161) (8320674243725000000000) := by simp only [q11EdgeS005G026082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 8320674243725000000000 < (13343068416656902607161 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G026082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (13343068416656902607161 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13343068416656902607161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 8320674243725000000000 * (13343068416656902607161 : Int) = (8320674243725000000000 : Int) * 1 * (13343068416656902607161 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G026082P08AtanMagnitude) = N3.frac (8320674243725000000000) (13343068416656902607161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G026082P08AtanReduced = N3.frac (8320674243725000000000) (13343068416656902607161) := by simp only [q11EdgeS005G026082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (13343068416656902607161 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (13343068416656902607161 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (8320674243725000000000 : Int) * 13343068416656902607161 = (8320674243725000000000 : Int) * 13343068416656902607161 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G026082P08AtanMagnitude) = q11EdgeS005G026082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G026082P08AtanIndex_exact : atIdx q11EdgeS005G026082P08AtanReduced = q11EdgeS005G026082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G026082P08AtanReduced = N3.frac (8320674243725000000000) (13343068416656902607161) := by simp only [q11EdgeS005G026082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (13343068416656902607161 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 13343068416656902607161 ≤ (8320674243725000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (13343068416656902607161 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 13343068416656902607161 ≤ (8320674243725000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (13343068416656902607161 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (8320674243725000000000 : Int) * 8 < (5 : Int) * 13343068416656902607161 := by decide +kernel
  have hBridge37 : q11EdgeS005G026082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G026082P08AtanIndex]
theorem q11EdgeS005G026082P08AtanRatio_exact : (q11EdgeS005G026082P08AtanReduced - (q11EdgeS005G026082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082P08AtanReduced * ((q11EdgeS005G026082P08AtanIndex : Rat) / 4)) = q11EdgeS005G026082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G026082P08AtanReduced = N3.frac (8320674243725000000000) (13343068416656902607161) := by simp only [q11EdgeS005G026082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G026082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G026082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G026082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G026082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (13343068416656902607161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26686136833313805214322 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((8320674243725000000000 : Int) * 2 - (1 : Int) * 13343068416656902607161) * (26686136833313805214322 : Int) = (3298280070793097392839 : Int) * 13343068416656902607161 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082P08AtanReduced - ((q11EdgeS005G026082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (3298280070793097392839) (26686136833313805214322) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (13343068416656902607161 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13343068416656902607161 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8320674243725000000000 : Int) * (1 : Int) * (13343068416656902607161 : Int) = (4160337121862500000000 : Int) * 13343068416656902607161 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P08AtanReduced * ((q11EdgeS005G026082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (4160337121862500000000) (13343068416656902607161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (13343068416656902607161 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13343068416656902607161 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 13343068416656902607161 + (4160337121862500000000 : Int) * 1) * (13343068416656902607161 : Int) = (17503405538519402607161 : Int) * 1 * 13343068416656902607161 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G026082P08AtanReduced * ((q11EdgeS005G026082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (17503405538519402607161) (13343068416656902607161) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (26686136833313805214322 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (13343068416656902607161 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35006811077038805214322 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17503405538519402607161 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (3298280070793097392839 : Int) * 13343068416656902607161 * (35006811077038805214322 : Int) = (3298280070793097392839 : Int) * 26686136833313805214322 * (17503405538519402607161 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G026082P08AtanReduced - ((q11EdgeS005G026082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P08AtanReduced * ((q11EdgeS005G026082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3298280070793097392839) (35006811077038805214322) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G026082P08AtanRatio = N3.frac (3298280070793097392839) (35006811077038805214322) := by simp only [q11EdgeS005G026082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (35006811077038805214322 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (35006811077038805214322 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3298280070793097392839 : Int) * 35006811077038805214322 = (3298280070793097392839 : Int) * 35006811077038805214322 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082P08AtanReduced - ((q11EdgeS005G026082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P08AtanReduced * ((q11EdgeS005G026082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082P08AtanDown_exact : rdn q11EdgeS005G026082P08AtanRatio = q11EdgeS005G026082P08AtanDown := by
  have hBridge1 : q11EdgeS005G026082P08AtanRatio = N3.frac (3298280070793097392839) (35006811077038805214322) := by simp only [q11EdgeS005G026082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (35006811077038805214322 : Nat) := by decide +kernel
  have hInt3 : (103594048641 : Int) * 35006811077038805214322 ≤ (3298280070793097392839 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3298280070793097392839 : Int) * 1099511627776 < ((103594048641 : Int)+1) * 35006811077038805214322 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G026082P08AtanRatio) = N3.frac (103594048641) 1099511627776 := root129_rdn_cert (103594048641 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P08AtanDown = N3.frac (103594048641) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (103594048641 : Int) * 1099511627776 = (103594048641 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G026082P08AtanRatio) = q11EdgeS005G026082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G026082P08AtanUp_exact : rup q11EdgeS005G026082P08AtanRatio = q11EdgeS005G026082P08AtanUp := by
  have hBridge1 : q11EdgeS005G026082P08AtanRatio = N3.frac (3298280070793097392839) (35006811077038805214322) := by simp only [q11EdgeS005G026082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (35006811077038805214322 : Nat) := by decide +kernel
  have hInt3 : ((103594048642 : Int)-1) * 35006811077038805214322 < (3298280070793097392839 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (3298280070793097392839 : Int) * 1099511627776 ≤ (103594048642 : Int) * 35006811077038805214322 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G026082P08AtanRatio) = N3.frac (103594048642) 1099511627776 := root129_rup_cert (103594048642 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P08AtanUp = N3.frac (51797024321) (549755813888) := by simp only [q11EdgeS005G026082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (103594048642 : Int) * 549755813888 = (51797024321 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G026082P08AtanRatio) = q11EdgeS005G026082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G026082P08AtanH0 : Rat := ((991240009820454091541976926294458604563062450143711893945982144736109690822412074745366800635747453092107497773443288303837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G026082P08AtanH1 : Rat := ((818002526480710442518950914781511034399769598069112424863116792373955109268928618745368180572652649 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G026082P08AtanH2 : Rat := ((135190492756865144611126171172444862897159411872052415532509414419189997277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G026082P08AtanH3 : Rat := ((15966325605361204033073363588978919757832401919495 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G026082P08AtanH4 : Rat := ((13201598473536416056246007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G026082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P08AtanP1 : Rat := ((10731726913833873946881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G026082P08AtanP2 : Rat := ((115169962553106324525280065975992896809628161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G026082P08AtanP3 : Rat := ((1235972586796410565894755775295717119866031649181862180495075715841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G026082P08AtanP4 : Rat := ((13264120274483913060998952705489618676506547593712734379142008694670413730586271084241921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G026082P08AtanP5 : Rat := ((142346916538008561307462865073833566393906839153512507518266951594720404569992653390053903057608886908107398401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G026082P08AtanP6 : Rat := ((1527628235312210649927599188330169937611720346444699773730258983246385683565312031478767041463572333991696801758909551175478578337281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G026082P08AtanH6_exact : hsum (-q11EdgeS005G026082P08AtanDown ^ 2) 6 0 = q11EdgeS005G026082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G026082P08AtanDown = N3.frac (103594048641) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103594048641 : Int) * (103594048641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10731726913833873946881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P08AtanDown ^ 2) = (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) := pow_two q11EdgeS005G026082P08AtanDown
  have hBridge8 : (q11EdgeS005G026082P08AtanDown ^ 2) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P08AtanDown ^ 2)) = N3.frac (-10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G026082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G026082P08AtanH5_exact : hsum (-q11EdgeS005G026082P08AtanDown ^ 2) 5 1 = q11EdgeS005G026082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G026082P08AtanDown = N3.frac (103594048641) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103594048641 : Int) * (103594048641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10731726913833873946881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P08AtanDown ^ 2) = (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) := pow_two q11EdgeS005G026082P08AtanDown
  have hBridge8 : (q11EdgeS005G026082P08AtanDown ^ 2) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P08AtanDown ^ 2)) = N3.frac (-10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10731726913833873946881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH6)) = q11EdgeS005G026082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P08AtanDown ^ 2) 5 0 q11EdgeS005G026082P08AtanH6 q11EdgeS005G026082P08AtanH5 q11EdgeS005G026082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_109671ba9d06fb07 : q11EdgeS005G026082P08AtanH4 = N3.frac (13201598473536416056246007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P08AtanH4_exact : hsum (-q11EdgeS005G026082P08AtanDown ^ 2) 4 2 = q11EdgeS005G026082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G026082P08AtanDown = N3.frac (103594048641) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103594048641 : Int) * (103594048641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10731726913833873946881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P08AtanDown ^ 2) = (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) := pow_two q11EdgeS005G026082P08AtanDown
  have hBridge8 : (q11EdgeS005G026082P08AtanDown ^ 2) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P08AtanDown ^ 2)) = N3.frac (-10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P08AtanH4 = N3.frac (13201598473536416056246007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_109671ba9d06fb07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10731726913833873946881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10731726913833873946881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH5) = N3.frac (-10731726913833873946881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10731726913833873946881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13201598473536416056246007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH5)) = N3.frac (13201598473536416056246007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13201598473536416056246007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13201598473536416056246007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH5)) = q11EdgeS005G026082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P08AtanDown ^ 2) 4 1 q11EdgeS005G026082P08AtanH5 q11EdgeS005G026082P08AtanH4 q11EdgeS005G026082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_33c4ef060c90b184 : q11EdgeS005G026082P08AtanH3 = N3.frac (15966325605361204033073363588978919757832401919495) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P08AtanH3_exact : hsum (-q11EdgeS005G026082P08AtanDown ^ 2) 3 3 = q11EdgeS005G026082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G026082P08AtanDown = N3.frac (103594048641) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103594048641 : Int) * (103594048641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10731726913833873946881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P08AtanDown ^ 2) = (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) := pow_two q11EdgeS005G026082P08AtanDown
  have hBridge8 : (q11EdgeS005G026082P08AtanDown ^ 2) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P08AtanDown ^ 2)) = N3.frac (-10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P08AtanH3 = N3.frac (15966325605361204033073363588978919757832401919495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_33c4ef060c90b184
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P08AtanH4 = N3.frac (13201598473536416056246007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_109671ba9d06fb07
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10731726913833873946881 : Int) * (13201598473536416056246007 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-15741772182675438166738510128599065483265150463 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH4) = N3.frac (-15741772182675438166738510128599065483265150463) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-15741772182675438166738510128599065483265150463 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15966325605361204033073363588978919757832401919495 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH4)) = N3.frac (15966325605361204033073363588978919757832401919495) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15966325605361204033073363588978919757832401919495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15966325605361204033073363588978919757832401919495 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH4)) = q11EdgeS005G026082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P08AtanDown ^ 2) 3 2 q11EdgeS005G026082P08AtanH4 q11EdgeS005G026082P08AtanH3 q11EdgeS005G026082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_45858b02f8b87ee5 : q11EdgeS005G026082P08AtanH2 = N3.frac (135190492756865144611126171172444862897159411872052415532509414419189997277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P08AtanH2_exact : hsum (-q11EdgeS005G026082P08AtanDown ^ 2) 2 4 = q11EdgeS005G026082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G026082P08AtanDown = N3.frac (103594048641) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103594048641 : Int) * (103594048641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10731726913833873946881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P08AtanDown ^ 2) = (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) := pow_two q11EdgeS005G026082P08AtanDown
  have hBridge8 : (q11EdgeS005G026082P08AtanDown ^ 2) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P08AtanDown ^ 2)) = N3.frac (-10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P08AtanH2 = N3.frac (135190492756865144611126171172444862897159411872052415532509414419189997277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45858b02f8b87ee5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P08AtanH3 = N3.frac (15966325605361204033073363588978919757832401919495) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_33c4ef060c90b184
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10731726913833873946881 : Int) * (15966325605361204033073363588978919757832401919495 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-171346246214089753357547276951972564311369637474048848570852616068345095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH3) = N3.frac (-171346246214089753357547276951972564311369637474048848570852616068345095) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-171346246214089753357547276951972564311369637474048848570852616068345095 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135190492756865144611126171172444862897159411872052415532509414419189997277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH3)) = N3.frac (135190492756865144611126171172444862897159411872052415532509414419189997277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135190492756865144611126171172444862897159411872052415532509414419189997277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135190492756865144611126171172444862897159411872052415532509414419189997277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH3)) = q11EdgeS005G026082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P08AtanDown ^ 2) 2 3 q11EdgeS005G026082P08AtanH3 q11EdgeS005G026082P08AtanH2 q11EdgeS005G026082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_115176bce591b292 : q11EdgeS005G026082P08AtanH1 = N3.frac (818002526480710442518950914781511034399769598069112424863116792373955109268928618745368180572652649) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P08AtanH1_exact : hsum (-q11EdgeS005G026082P08AtanDown ^ 2) 1 5 = q11EdgeS005G026082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G026082P08AtanDown = N3.frac (103594048641) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103594048641 : Int) * (103594048641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10731726913833873946881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P08AtanDown ^ 2) = (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) := pow_two q11EdgeS005G026082P08AtanDown
  have hBridge8 : (q11EdgeS005G026082P08AtanDown ^ 2) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P08AtanDown ^ 2)) = N3.frac (-10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P08AtanH1 = N3.frac (818002526480710442518950914781511034399769598069112424863116792373955109268928618745368180572652649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_115176bce591b292
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P08AtanH2 = N3.frac (135190492756865144611126171172444862897159411872052415532509414419189997277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45858b02f8b87ee5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10731726913833873946881 : Int) * (135190492756865144611126171172444862897159411872052415532509414419189997277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1450827449613313067710814031255509907423881012732963855498075545866495052205997671157407632643037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH2) = N3.frac (-1450827449613313067710814031255509907423881012732963855498075545866495052205997671157407632643037) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1450827449613313067710814031255509907423881012732963855498075545866495052205997671157407632643037 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818002526480710442518950914781511034399769598069112424863116792373955109268928618745368180572652649 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH2)) = N3.frac (818002526480710442518950914781511034399769598069112424863116792373955109268928618745368180572652649) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818002526480710442518950914781511034399769598069112424863116792373955109268928618745368180572652649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818002526480710442518950914781511034399769598069112424863116792373955109268928618745368180572652649 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH2)) = q11EdgeS005G026082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P08AtanDown ^ 2) 1 4 q11EdgeS005G026082P08AtanH2 q11EdgeS005G026082P08AtanH1 q11EdgeS005G026082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e61e8ad0c9cd8f11 : q11EdgeS005G026082P08AtanH0 = N3.frac (991240009820454091541976926294458604563062450143711893945982144736109690822412074745366800635747453092107497773443288303837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P08AtanH0_exact : hsum (-q11EdgeS005G026082P08AtanDown ^ 2) 0 6 = q11EdgeS005G026082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G026082P08AtanDown = N3.frac (103594048641) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103594048641 : Int) * (103594048641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10731726913833873946881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P08AtanDown ^ 2) = (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) := pow_two q11EdgeS005G026082P08AtanDown
  have hBridge8 : (q11EdgeS005G026082P08AtanDown ^ 2) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P08AtanDown ^ 2)) = N3.frac (-10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P08AtanH0 = N3.frac (991240009820454091541976926294458604563062450143711893945982144736109690822412074745366800635747453092107497773443288303837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e61e8ad0c9cd8f11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P08AtanH1 = N3.frac (818002526480710442518950914781511034399769598069112424863116792373955109268928618745368180572652649) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_115176bce591b292
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10731726913833873946881 : Int) * (818002526480710442518950914781511034399769598069112424863116792373955109268928618745368180572652649 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2926193243005715475551954926700967053874280095539158493821707532039643654071785187046660377105612010715223436064496645923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH1) = N3.frac (-2926193243005715475551954926700967053874280095539158493821707532039643654071785187046660377105612010715223436064496645923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2926193243005715475551954926700967053874280095539158493821707532039643654071785187046660377105612010715223436064496645923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991240009820454091541976926294458604563062450143711893945982144736109690822412074745366800635747453092107497773443288303837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH1)) = N3.frac (991240009820454091541976926294458604563062450143711893945982144736109690822412074745366800635747453092107497773443288303837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991240009820454091541976926294458604563062450143711893945982144736109690822412074745366800635747453092107497773443288303837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991240009820454091541976926294458604563062450143711893945982144736109690822412074745366800635747453092107497773443288303837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P08AtanDown ^ 2)) * q11EdgeS005G026082P08AtanH1)) = q11EdgeS005G026082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P08AtanDown ^ 2) 0 5 q11EdgeS005G026082P08AtanH1 q11EdgeS005G026082P08AtanH0 q11EdgeS005G026082P08AtanH1_exact hBridge33
theorem q11EdgeS005G026082P08AtanP0_exact : (q11EdgeS005G026082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G026082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b563cbc55c299638 : q11EdgeS005G026082P08AtanP1 = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P08AtanP1_exact : (q11EdgeS005G026082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G026082P08AtanP1 = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b563cbc55c299638
  have hBridge2 : q11EdgeS005G026082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P08AtanDown = N3.frac (103594048641) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103594048641 : Int) * (103594048641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10731726913833873946881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P08AtanDown ^ 2) = (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) := pow_two q11EdgeS005G026082P08AtanDown
  have hBridge10 : (q11EdgeS005G026082P08AtanDown ^ 2) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10731726913833873946881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10731726913833873946881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P08AtanP0 * (q11EdgeS005G026082P08AtanDown ^ 2)) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10731726913833873946881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10731726913833873946881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P08AtanP0 * (q11EdgeS005G026082P08AtanDown ^ 2)) = q11EdgeS005G026082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P08AtanDown ^ 2) 0 q11EdgeS005G026082P08AtanP0 q11EdgeS005G026082P08AtanP1 q11EdgeS005G026082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1a34a38a2bac74d7 : q11EdgeS005G026082P08AtanP2 = N3.frac (115169962553106324525280065975992896809628161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P08AtanP2_exact : (q11EdgeS005G026082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G026082P08AtanP2 = N3.frac (115169962553106324525280065975992896809628161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a34a38a2bac74d7
  have hBridge2 : q11EdgeS005G026082P08AtanP1 = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b563cbc55c299638
  have hBridge3 : q11EdgeS005G026082P08AtanDown = N3.frac (103594048641) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103594048641 : Int) * (103594048641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10731726913833873946881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P08AtanDown ^ 2) = (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) := pow_two q11EdgeS005G026082P08AtanDown
  have hBridge10 : (q11EdgeS005G026082P08AtanDown ^ 2) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10731726913833873946881 : Int) * (10731726913833873946881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (115169962553106324525280065975992896809628161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P08AtanP1 * (q11EdgeS005G026082P08AtanDown ^ 2)) = N3.frac (115169962553106324525280065975992896809628161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115169962553106324525280065975992896809628161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (115169962553106324525280065975992896809628161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P08AtanP1 * (q11EdgeS005G026082P08AtanDown ^ 2)) = q11EdgeS005G026082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P08AtanDown ^ 2) 1 q11EdgeS005G026082P08AtanP1 q11EdgeS005G026082P08AtanP2 q11EdgeS005G026082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6d77a7e5b6dfb3e9 : q11EdgeS005G026082P08AtanP3 = N3.frac (1235972586796410565894755775295717119866031649181862180495075715841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P08AtanP3_exact : (q11EdgeS005G026082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G026082P08AtanP3 = N3.frac (1235972586796410565894755775295717119866031649181862180495075715841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d77a7e5b6dfb3e9
  have hBridge2 : q11EdgeS005G026082P08AtanP2 = N3.frac (115169962553106324525280065975992896809628161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a34a38a2bac74d7
  have hBridge3 : q11EdgeS005G026082P08AtanDown = N3.frac (103594048641) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103594048641 : Int) * (103594048641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10731726913833873946881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P08AtanDown ^ 2) = (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) := pow_two q11EdgeS005G026082P08AtanDown
  have hBridge10 : (q11EdgeS005G026082P08AtanDown ^ 2) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115169962553106324525280065975992896809628161 : Int) * (10731726913833873946881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1235972586796410565894755775295717119866031649181862180495075715841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P08AtanP2 * (q11EdgeS005G026082P08AtanDown ^ 2)) = N3.frac (1235972586796410565894755775295717119866031649181862180495075715841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1235972586796410565894755775295717119866031649181862180495075715841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1235972586796410565894755775295717119866031649181862180495075715841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P08AtanP2 * (q11EdgeS005G026082P08AtanDown ^ 2)) = q11EdgeS005G026082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P08AtanDown ^ 2) 2 q11EdgeS005G026082P08AtanP2 q11EdgeS005G026082P08AtanP3 q11EdgeS005G026082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1faae2fc04c4a8e7 : q11EdgeS005G026082P08AtanP4 = N3.frac (13264120274483913060998952705489618676506547593712734379142008694670413730586271084241921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P08AtanP4_exact : (q11EdgeS005G026082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G026082P08AtanP4 = N3.frac (13264120274483913060998952705489618676506547593712734379142008694670413730586271084241921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1faae2fc04c4a8e7
  have hBridge2 : q11EdgeS005G026082P08AtanP3 = N3.frac (1235972586796410565894755775295717119866031649181862180495075715841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6d77a7e5b6dfb3e9
  have hBridge3 : q11EdgeS005G026082P08AtanDown = N3.frac (103594048641) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103594048641 : Int) * (103594048641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10731726913833873946881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P08AtanDown ^ 2) = (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) := pow_two q11EdgeS005G026082P08AtanDown
  have hBridge10 : (q11EdgeS005G026082P08AtanDown ^ 2) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1235972586796410565894755775295717119866031649181862180495075715841 : Int) * (10731726913833873946881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13264120274483913060998952705489618676506547593712734379142008694670413730586271084241921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P08AtanP3 * (q11EdgeS005G026082P08AtanDown ^ 2)) = N3.frac (13264120274483913060998952705489618676506547593712734379142008694670413730586271084241921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13264120274483913060998952705489618676506547593712734379142008694670413730586271084241921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13264120274483913060998952705489618676506547593712734379142008694670413730586271084241921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P08AtanP3 * (q11EdgeS005G026082P08AtanDown ^ 2)) = q11EdgeS005G026082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P08AtanDown ^ 2) 3 q11EdgeS005G026082P08AtanP3 q11EdgeS005G026082P08AtanP4 q11EdgeS005G026082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cf79ccbb20baed3d : q11EdgeS005G026082P08AtanP5 = N3.frac (142346916538008561307462865073833566393906839153512507518266951594720404569992653390053903057608886908107398401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P08AtanP5_exact : (q11EdgeS005G026082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G026082P08AtanP5 = N3.frac (142346916538008561307462865073833566393906839153512507518266951594720404569992653390053903057608886908107398401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf79ccbb20baed3d
  have hBridge2 : q11EdgeS005G026082P08AtanP4 = N3.frac (13264120274483913060998952705489618676506547593712734379142008694670413730586271084241921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1faae2fc04c4a8e7
  have hBridge3 : q11EdgeS005G026082P08AtanDown = N3.frac (103594048641) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103594048641 : Int) * (103594048641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10731726913833873946881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P08AtanDown ^ 2) = (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) := pow_two q11EdgeS005G026082P08AtanDown
  have hBridge10 : (q11EdgeS005G026082P08AtanDown ^ 2) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13264120274483913060998952705489618676506547593712734379142008694670413730586271084241921 : Int) * (10731726913833873946881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (142346916538008561307462865073833566393906839153512507518266951594720404569992653390053903057608886908107398401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P08AtanP4 * (q11EdgeS005G026082P08AtanDown ^ 2)) = N3.frac (142346916538008561307462865073833566393906839153512507518266951594720404569992653390053903057608886908107398401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142346916538008561307462865073833566393906839153512507518266951594720404569992653390053903057608886908107398401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (142346916538008561307462865073833566393906839153512507518266951594720404569992653390053903057608886908107398401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P08AtanP4 * (q11EdgeS005G026082P08AtanDown ^ 2)) = q11EdgeS005G026082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P08AtanDown ^ 2) 4 q11EdgeS005G026082P08AtanP4 q11EdgeS005G026082P08AtanP5 q11EdgeS005G026082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8e1632c0cbb47eaa : q11EdgeS005G026082P08AtanP6 = N3.frac (1527628235312210649927599188330169937611720346444699773730258983246385683565312031478767041463572333991696801758909551175478578337281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P08AtanP6_exact : (q11EdgeS005G026082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G026082P08AtanP6 = N3.frac (1527628235312210649927599188330169937611720346444699773730258983246385683565312031478767041463572333991696801758909551175478578337281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8e1632c0cbb47eaa
  have hBridge2 : q11EdgeS005G026082P08AtanP5 = N3.frac (142346916538008561307462865073833566393906839153512507518266951594720404569992653390053903057608886908107398401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cf79ccbb20baed3d
  have hBridge3 : q11EdgeS005G026082P08AtanDown = N3.frac (103594048641) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103594048641 : Int) * (103594048641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10731726913833873946881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P08AtanDown ^ 2) = (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanDown) := pow_two q11EdgeS005G026082P08AtanDown
  have hBridge10 : (q11EdgeS005G026082P08AtanDown ^ 2) = N3.frac (10731726913833873946881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142346916538008561307462865073833566393906839153512507518266951594720404569992653390053903057608886908107398401 : Int) * (10731726913833873946881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1527628235312210649927599188330169937611720346444699773730258983246385683565312031478767041463572333991696801758909551175478578337281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P08AtanP5 * (q11EdgeS005G026082P08AtanDown ^ 2)) = N3.frac (1527628235312210649927599188330169937611720346444699773730258983246385683565312031478767041463572333991696801758909551175478578337281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1527628235312210649927599188330169937611720346444699773730258983246385683565312031478767041463572333991696801758909551175478578337281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1527628235312210649927599188330169937611720346444699773730258983246385683565312031478767041463572333991696801758909551175478578337281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P08AtanP5 * (q11EdgeS005G026082P08AtanDown ^ 2)) = q11EdgeS005G026082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P08AtanDown ^ 2) 5 q11EdgeS005G026082P08AtanP5 q11EdgeS005G026082P08AtanP6 q11EdgeS005G026082P08AtanP5_exact hBridge19
def q11EdgeS005G026082P08AtanSeries : QI := ⟨((1613825729279363254860583327701960358882611589810790297222260561176940587960787419928750782641533390322169682475965358398434023479256220455662006298132392717311 : Rat) / (5005 * 2 ^ 520)), ((1613825729295109461314074878390820428226478442534007284185863528618818538233917849509138557016280324883362565223292103645548746816855623418996303045039992591361 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G026082P08AtanShifted : QI := ⟨((913515129119640549267336571461828366343984927951616606078268861477325562815292248262263305125454177202007405984263379581405018114764854593925835362261878207092765817603462607 : Rat) / (477313995361328125 * 2 ^ 520)), ((182703025824228444907305485427950255028356789733712416016408695720767361938595178976545518313283576239954963028366691786774804880217233763072509039498672538833541996105045309 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G026082P08AtanPositive : QI := ⟨((331994151474893709092093817413503044014519495020330396381097578205290797043287079970312391635602809348637855327141154755674733241110146134863130337803881775466122886831532739 : Rat) / (95462799072265625 * 2 ^ 520)), ((1659970757375970220737851602741698223900104503034908522787684654873188001729800983120686819444480448814552069199321428284112766418901263973452927708756971560521513237371841073 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G026082P08AtanValue : QI := ⟨((-1114033755269 : Rat) / 1099511627776), ((-1114033755267 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b29a963e8ac7c057 : q11EdgeS005G026082P08AtanSeries.lo = N3.frac (1613825729279363254860583327701960358882611589810790297222260561176940587960787419928750782641533390322169682475965358398434023479256220455662006298132392717311) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cad5c987bb34f02d : q11EdgeS005G026082P08AtanSeries.hi = N3.frac (1613825729295109461314074878390820428226478442534007284185863528618818538233917849509138557016280324883362565223292103645548746816855623418996303045039992591361) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P08AtanSeries_exact : atser q11EdgeS005G026082P08AtanRatio = q11EdgeS005G026082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G026082P08AtanRatio q11EdgeS005G026082P08AtanDown q11EdgeS005G026082P08AtanUp q11EdgeS005G026082P08AtanH0 q11EdgeS005G026082P08AtanP6 q11EdgeS005G026082P08AtanSeries
    q11EdgeS005G026082P08AtanDown_exact q11EdgeS005G026082P08AtanUp_exact q11EdgeS005G026082P08AtanH0_exact q11EdgeS005G026082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P08AtanDown = N3.frac (103594048641) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P08AtanUp = N3.frac (51797024321) (549755813888) := by simp only [q11EdgeS005G026082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P08AtanH0 = N3.frac (991240009820454091541976926294458604563062450143711893945982144736109690822412074745366800635747453092107497773443288303837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e61e8ad0c9cd8f11
  have hBridge7 : q11EdgeS005G026082P08AtanP6 = N3.frac (1527628235312210649927599188330169937611720346444699773730258983246385683565312031478767041463572333991696801758909551175478578337281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8e1632c0cbb47eaa
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (103594048641 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G026082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (103594048641 : Int) * (991240009820454091541976926294458604563062450143711893945982144736109690822412074745366800635747453092107497773443288303837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (102686565792245438835907024395847816569866876012108327381730307728310049420168427764117256034446171379015649977542883206602676564935517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanH0) = N3.frac (102686565792245438835907024395847816569866876012108327381730307728310049420168427764117256034446171379015649977542883206602676564935517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (103594048641 : Int) * (1527628235312210649927599188330169937611720346444699773730258983246385683565312031478767041463572333991696801758909551175478578337281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (158253193714298143889837933444227744084744492941281599776454143123953282590710968889353916052084976197157736171536610399592006570725816817685121 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanP6) = N3.frac (158253193714298143889837933444227744084744492941281599776454143123953282590710968889353916052084976197157736171536610399592006570725816817685121) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (158253193714298143889837933444227744084744492941281599776454143123953282590710968889353916052084976197157736171536610399592006570725816817685121 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (158253193714298143889837933444227744084744492941281599776454143123953282590710968889353916052084976197157736171536610399592006570725816817685121 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanP6) / (13 : Rat)) = N3.frac (158253193714298143889837933444227744084744492941281599776454143123953282590710968889353916052084976197157736171536610399592006570725816817685121) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((102686565792245438835907024395847816569866876012108327381730307728310049420168427764117256034446171379015649977542883206602676564935517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (158253193714298143889837933444227744084744492941281599776454143123953282590710968889353916052084976197157736171536610399592006570725816817685121 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1613825729279363254860583327701960358882611589810790297222260561176940587960787419928750782641533390322169682475965358398434023479256220455662006298132392717311 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanH0) - ((q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanP6) / (13 : Rat))) = N3.frac (1613825729279363254860583327701960358882611589810790297222260561176940587960787419928750782641533390322169682475965358398434023479256220455662006298132392717311) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((102686565792245438835907024395847816569866876012108327381730307728310049420168427764117256034446171379015649977542883206602676564935517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (158253193714298143889837933444227744084744492941281599776454143123953282590710968889353916052084976197157736171536610399592006570725816817685121 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1613825729279485109819743337272755534091363645173735550481825348008768457650992863956345630087578192837529787907637169855286106669263906300721465177082010260481 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanH0) + ((q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanP6) / (13 : Rat))) = N3.frac (1613825729279485109819743337272755534091363645173735550481825348008768457650992863956345630087578192837529787907637169855286106669263906300721465177082010260481) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((51797024321 : Int) * 1099511627776 - (103594048641 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G026082P08AtanUp - q11EdgeS005G026082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1613825729279485109819743337272755534091363645173735550481825348008768457650992863956345630087578192837529787907637169855286106669263906300721465177082010260481 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1613825729295109461314074878390820428226478442534007284185863528618818538233917849509138557016280324883362565223292103645548746816855623418996303045039992591361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanH0) + ((q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P08AtanUp - q11EdgeS005G026082P08AtanDown)) = N3.frac (1613825729295109461314074878390820428226478442534007284185863528618818538233917849509138557016280324883362565223292103645548746816855623418996303045039992591361) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G026082P08AtanSeries.lo = N3.frac (1613825729279363254860583327701960358882611589810790297222260561176940587960787419928750782641533390322169682475965358398434023479256220455662006298132392717311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b29a963e8ac7c057
  have hBridge52 : q11EdgeS005G026082P08AtanSeries.hi = N3.frac (1613825729295109461314074878390820428226478442534007284185863528618818538233917849509138557016280324883362565223292103645548746816855623418996303045039992591361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cad5c987bb34f02d
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1613825729279363254860583327701960358882611589810790297222260561176940587960787419928750782641533390322169682475965358398434023479256220455662006298132392717311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1613825729279363254860583327701960358882611589810790297222260561176940587960787419928750782641533390322169682475965358398434023479256220455662006298132392717311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanH0) - ((q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanP6) / (13 : Rat))) = q11EdgeS005G026082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1613825729295109461314074878390820428226478442534007284185863528618818538233917849509138557016280324883362565223292103645548746816855623418996303045039992591361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1613825729295109461314074878390820428226478442534007284185863528618818538233917849509138557016280324883362565223292103645548746816855623418996303045039992591361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanH0) + ((q11EdgeS005G026082P08AtanDown * q11EdgeS005G026082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P08AtanUp - q11EdgeS005G026082P08AtanDown)) = q11EdgeS005G026082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f80d5338bb382341 : q11EdgeS005G026082P08AtanShifted.lo = N3.frac (913515129119640549267336571461828366343984927951616606078268861477325562815292248262263305125454177202007405984263379581405018114764854593925835362261878207092765817603462607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c760036e6fd77043 : q11EdgeS005G026082P08AtanShifted.hi = N3.frac (182703025824228444907305485427950255028356789733712416016408695720767361938595178976545518313283576239954963028366691786774804880217233763072509039498672538833541996105045309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P08AtanShifted_exact : atanS q11EdgeS005G026082P08AtanReduced = q11EdgeS005G026082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G026082P08AtanReduced q11EdgeS005G026082P08AtanRatio q11EdgeS005G026082P08AtanIndex q11EdgeS005G026082P08AtanSeries q11EdgeS005G026082P08AtanShifted
    q11EdgeS005G026082P08AtanIndex_exact q11EdgeS005G026082P08AtanRatio_exact q11EdgeS005G026082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P08AtanSeries.lo = N3.frac (1613825729279363254860583327701960358882611589810790297222260561176940587960787419928750782641533390322169682475965358398434023479256220455662006298132392717311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b29a963e8ac7c057
  have hBridge9 : q11EdgeS005G026082P08AtanSeries.hi = N3.frac (1613825729295109461314074878390820428226478442534007284185863528618818538233917849509138557016280324883362565223292103645548746816855623418996303045039992591361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cad5c987bb34f02d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1613825729279363254860583327701960358882611589810790297222260561176940587960787419928750782641533390322169682475965358398434023479256220455662006298132392717311 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (913515129119640549267336571461828366343984927951616606078268861477325562815292248262263305125454177202007405984263379581405018114764854593925835362261878207092765817603462607 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G026082P08AtanSeries.lo) = N3.frac (913515129119640549267336571461828366343984927951616606078268861477325562815292248262263305125454177202007405984263379581405018114764854593925835362261878207092765817603462607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1613825729295109461314074878390820428226478442534007284185863528618818538233917849509138557016280324883362565223292103645548746816855623418996303045039992591361 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (182703025824228444907305485427950255028356789733712416016408695720767361938595178976545518313283576239954963028366691786774804880217233763072509039498672538833541996105045309 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G026082P08AtanSeries.hi) = N3.frac (182703025824228444907305485427950255028356789733712416016408695720767361938595178976545518313283576239954963028366691786774804880217233763072509039498672538833541996105045309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G026082P08AtanShifted.lo = N3.frac (913515129119640549267336571461828366343984927951616606078268861477325562815292248262263305125454177202007405984263379581405018114764854593925835362261878207092765817603462607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f80d5338bb382341
  have hBridge21 : q11EdgeS005G026082P08AtanShifted.hi = N3.frac (182703025824228444907305485427950255028356789733712416016408695720767361938595178976545518313283576239954963028366691786774804880217233763072509039498672538833541996105045309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c760036e6fd77043
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (913515129119640549267336571461828366343984927951616606078268861477325562815292248262263305125454177202007405984263379581405018114764854593925835362261878207092765817603462607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (913515129119640549267336571461828366343984927951616606078268861477325562815292248262263305125454177202007405984263379581405018114764854593925835362261878207092765817603462607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G026082P08AtanSeries.lo) = q11EdgeS005G026082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (182703025824228444907305485427950255028356789733712416016408695720767361938595178976545518313283576239954963028366691786774804880217233763072509039498672538833541996105045309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (182703025824228444907305485427950255028356789733712416016408695720767361938595178976545518313283576239954963028366691786774804880217233763072509039498672538833541996105045309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G026082P08AtanSeries.hi) = q11EdgeS005G026082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G026082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1ccea49531e42a17 : q11EdgeS005G026082P08AtanPositive.lo = N3.frac (331994151474893709092093817413503044014519495020330396381097578205290797043287079970312391635602809348637855327141154755674733241110146134863130337803881775466122886831532739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e35c2a8d0c52679 : q11EdgeS005G026082P08AtanPositive.hi = N3.frac (1659970757375970220737851602741698223900104503034908522787684654873188001729800983120686819444480448814552069199321428284112766418901263973452927708756971560521513237371841073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P08AtanPositive_exact : atanP q11EdgeS005G026082P08AtanMagnitude = q11EdgeS005G026082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082P08AtanMagnitude q11EdgeS005G026082P08AtanReduced q11EdgeS005G026082P08AtanShifted q11EdgeS005G026082P08AtanPositive
    q11EdgeS005G026082P08AtanReduced_exact q11EdgeS005G026082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P08AtanMagnitude = N3.frac (13343068416656902607161) (8320674243725000000000) := by simp only [q11EdgeS005G026082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 8320674243725000000000 < (13343068416656902607161 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G026082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G026082P08AtanShifted.lo = N3.frac (913515129119640549267336571461828366343984927951616606078268861477325562815292248262263305125454177202007405984263379581405018114764854593925835362261878207092765817603462607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f80d5338bb382341
  have hBridge24 : q11EdgeS005G026082P08AtanShifted.hi = N3.frac (182703025824228444907305485427950255028356789733712416016408695720767361938595178976545518313283576239954963028366691786774804880217233763072509039498672538833541996105045309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c760036e6fd77043
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (182703025824228444907305485427950255028356789733712416016408695720767361938595178976545518313283576239954963028366691786774804880217233763072509039498672538833541996105045309 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (331994151474893709092093817413503044014519495020330396381097578205290797043287079970312391635602809348637855327141154755674733241110146134863130337803881775466122886831532739 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082P08AtanShifted.hi) = N3.frac (331994151474893709092093817413503044014519495020330396381097578205290797043287079970312391635602809348637855327141154755674733241110146134863130337803881775466122886831532739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (913515129119640549267336571461828366343984927951616606078268861477325562815292248262263305125454177202007405984263379581405018114764854593925835362261878207092765817603462607 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1659970757375970220737851602741698223900104503034908522787684654873188001729800983120686819444480448814552069199321428284112766418901263973452927708756971560521513237371841073 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082P08AtanShifted.lo) = N3.frac (1659970757375970220737851602741698223900104503034908522787684654873188001729800983120686819444480448814552069199321428284112766418901263973452927708756971560521513237371841073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G026082P08AtanPositive.lo = N3.frac (331994151474893709092093817413503044014519495020330396381097578205290797043287079970312391635602809348637855327141154755674733241110146134863130337803881775466122886831532739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ccea49531e42a17
  have hBridge46 : q11EdgeS005G026082P08AtanPositive.hi = N3.frac (1659970757375970220737851602741698223900104503034908522787684654873188001729800983120686819444480448814552069199321428284112766418901263973452927708756971560521513237371841073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e35c2a8d0c52679
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (331994151474893709092093817413503044014519495020330396381097578205290797043287079970312391635602809348637855327141154755674733241110146134863130337803881775466122886831532739 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (331994151474893709092093817413503044014519495020330396381097578205290797043287079970312391635602809348637855327141154755674733241110146134863130337803881775466122886831532739 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G026082P08AtanShifted.hi) = q11EdgeS005G026082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1659970757375970220737851602741698223900104503034908522787684654873188001729800983120686819444480448814552069199321428284112766418901263973452927708756971560521513237371841073 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1659970757375970220737851602741698223900104503034908522787684654873188001729800983120686819444480448814552069199321428284112766418901263973452927708756971560521513237371841073 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G026082P08AtanShifted.lo) = q11EdgeS005G026082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G026082P08AtanValue_exact : atanI q11EdgeS005G026082P08AtanArgument = q11EdgeS005G026082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G026082P08AtanArgument q11EdgeS005G026082P08AtanMagnitude q11EdgeS005G026082P08AtanPositive q11EdgeS005G026082P08AtanValue
    q11EdgeS005G026082P08AtanMagnitude_exact q11EdgeS005G026082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P08AtanArgument = N3.frac (-13343068416656902607161) (8320674243725000000000) := by simp only [q11EdgeS005G026082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-13343068416656902607161 : Int) * 1 < (0 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P08AtanPositive.lo = N3.frac (331994151474893709092093817413503044014519495020330396381097578205290797043287079970312391635602809348637855327141154755674733241110146134863130337803881775466122886831532739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ccea49531e42a17
  have hBridge10 : q11EdgeS005G026082P08AtanPositive.hi = N3.frac (1659970757375970220737851602741698223900104503034908522787684654873188001729800983120686819444480448814552069199321428284112766418901263973452927708756971560521513237371841073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e35c2a8d0c52679
  have hBridge11 : (-q11EdgeS005G026082P08AtanPositive.hi) = N3.frac (-1659970757375970220737851602741698223900104503034908522787684654873188001729800983120686819444480448814552069199321428284112766418901263973452927708756971560521513237371841073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1659970757375970220737851602741698223900104503034908522787684654873188001729800983120686819444480448814552069199321428284112766418901263973452927708756971560521513237371841073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-1114033755269 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (-1659970757375970220737851602741698223900104503034908522787684654873188001729800983120686819444480448814552069199321428284112766418901263973452927708756971560521513237371841073 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1082656488505431641458686131513905888832990254188236349783659720180842444239956553251078736993401430487541436549614405367684310088585421596456312768135152910555545639795556352 rfl
  have hInt14 : (-1659970757375970220737851602741698223900104503034908522787684654873188001729800983120686819444480448814552069199321428284112766418901263973452927708756971560521513237371841073 : Int) * 1099511627776 < ((-1114033755269 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 555675510746587364482915311748307486851439089856317577352727609551272520860583061467997944215713600166477348856229410172428926812630217626734615290347535089444454360204443647 rfl
  have hBridge15 : (rdn (-q11EdgeS005G026082P08AtanPositive.hi)) = N3.frac (-1114033755269) 1099511627776 := root129_rdn_cert (-1114033755269 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G026082P08AtanPositive.lo) = N3.frac (-331994151474893709092093817413503044014519495020330396381097578205290797043287079970312391635602809348637855327141154755674733241110146134863130337803881775466122886831532739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (331994151474893709092093817413503044014519495020330396381097578205290797043287079970312391635602809348637855327141154755674733241110146134863130337803881775466122886831532739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((-1114033755267 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (-331994151474893709092093817413503044014519495020330396381097578205290797043287079970312391635602809348637855327141154755674733241110146134863130337803881775466122886831532739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 219086783575847752207974657109436624024672252025387459697851653673956799910112926522929736176497713219119793756919479875640965559897535062704646967142360356213203057074241535 rfl
  have hInt19 : (-331994151474893709092093817413503044014519495020330396381097578205290797043287079970312391635602809348637855327141154755674733241110146134863130337803881775466122886831532739 : Int) * 1099511627776 ≤ (-1114033755267 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 108579616274556048980345631543006051112213616783523325729425812272466193109994996420885600065325292911683963324249283232381681820345592781933538644554177243786796942925758464 rfl
  have hBridge20 : (rup (-q11EdgeS005G026082P08AtanPositive.lo)) = N3.frac (-1114033755267) 1099511627776 := root129_rup_cert (-1114033755267 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G026082P08AtanValue.lo = N3.frac (-1114033755269) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G026082P08AtanValue.hi = N3.frac (-1114033755267) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1114033755269 : Int) * 1099511627776 = (-1114033755269 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G026082P08AtanPositive.hi)) = q11EdgeS005G026082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1114033755267 : Int) * 1099511627776 = (-1114033755267 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G026082P08AtanPositive.lo)) = q11EdgeS005G026082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G026082P08 : EV := ⟨⟨((25468648067 : Rat) / 274877906944), ((6367162017 : Rat) / 68719476736)⟩, ⟨((157311238783 : Rat) / 549755813888), ((314622477567 : Rat) / 1099511627776)⟩, ⟨((-1114033755269 : Rat) / 1099511627776), ((-1114033755267 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G026082P08AtU_exact : edge q11EdgeS005G026082P08U q11EdgeS005G026082Y = q11EdgeS005G026082P08 := by
  refine q11Edge082_exact q11EdgeS005G026082P08U q11EdgeS005G026082Y q11EdgeS005G026082P08LogArgument q11EdgeS005G026082P08AtanArgument q11EdgeS005G026082P08LogValue q11EdgeS005G026082P08AtanValue q11EdgeS005G026082P08
    q11EdgeS005G026082P08LogArgument_exact q11EdgeS005G026082P08AtanArgument_exact q11EdgeS005G026082P08LogValue_exact q11EdgeS005G026082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P08U = N3.frac (-13343068416656902607161) (11811754332707400805000) := by simp only [q11EdgeS005G026082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-13343068416656902607161 : Int) * 1 < (0 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge19 : q11EdgeS005G026082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2362350866541480161 ≤ (1664134848745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G026082P08LogValue.lo = N3.frac (157311238783) (274877906944) := by simp only [q11EdgeS005G026082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G026082P08LogValue.hi = N3.frac (314622477567) (549755813888) := by simp only [q11EdgeS005G026082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (157311238783 : Int) * (549755813888 : Int) = (157311238783 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P08LogValue.lo) = N3.frac (157311238783) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (314622477567 : Int) * (1099511627776 : Int) = (314622477567 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P08LogValue.hi) = N3.frac (314622477567) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G026082P08AtanValue.lo = N3.frac (-1114033755269) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G026082P08AtanValue.hi = N3.frac (-1114033755267) (1099511627776) := by simp only [q11EdgeS005G026082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((314622477567 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-784889150209 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P08LogValue.hi) - (1 : Rat)) = N3.frac (-784889150209) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (12987161233245334936227602759680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-13343068416656902607161 : Int) * (-784889150209 : Int) * (12987161233245334936227602759680000 : Int) = (10472829630730383428048673848046649 : Int) * 11811754332707400805000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P08LogValue.hi) - (1 : Rat))) = N3.frac (10472829630730383428048673848046649) (12987161233245334936227602759680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1664134848745000000 : Int) * (-1114033755269 : Int) * (40584878853891671675711258624 : Int) = (-28967224919084400965428203125 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G026082Y * q11EdgeS005G026082P08AtanValue.lo) = N3.frac (-28967224919084400965428203125) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12987161233245334936227602759680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (12987161233245334936227602759680000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((10472829630730383428048673848046649 : Int) * 40584878853891671675711258624 + (-28967224919084400965428203125 : Int) * 12987161233245334936227602759680000) * (12987161233245334936227602759680000 : Int) = (1203317656623375119111648848046649 : Int) * 12987161233245334936227602759680000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P08AtanValue.lo)) = N3.frac (1203317656623375119111648848046649) (12987161233245334936227602759680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((157311238783 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-392444575105 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P08LogValue.lo) - (1 : Rat)) = N3.frac (-392444575105) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1298716123324533493622760275968000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-13343068416656902607161 : Int) * (-392444575105 : Int) * (1298716123324533493622760275968000 : Int) = (1047282963074372649646533075065381 : Int) * 11811754332707400805000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P08LogValue.lo) - (1 : Rat))) = N3.frac (1047282963074372649646533075065381) (1298716123324533493622760275968000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1664134848745000000 : Int) * (-1114033755267 : Int) * (40584878853891671675711258624 : Int) = (-28967224919032396751404921875 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G026082Y * q11EdgeS005G026082P08AtanValue.hi) = N3.frac (-28967224919032396751404921875) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1298716123324533493622760275968000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1298716123324533493622760275968000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((1047282963074372649646533075065381 : Int) * 40584878853891671675711258624 + (-28967224919032396751404921875 : Int) * 1298716123324533493622760275968000) * (1298716123324533493622760275968000 : Int) = (120331765665335953601575575065381 : Int) * 1298716123324533493622760275968000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P08AtanValue.hi)) = N3.frac (120331765665335953601575575065381) (1298716123324533493622760275968000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12987161233245334936227602759680000 : Nat) := by decide +kernel
  have hInt79 : (101874592268 : Int) * 12987161233245334936227602759680000 ≤ (1203317656623375119111648848046649 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1203317656623375119111648848046649 : Int) * 1099511627776 < ((101874592268 : Int)+1) * 12987161233245334936227602759680000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P08AtanValue.lo))) = N3.frac (101874592268) 1099511627776 := root129_rdn_cert (101874592268 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1298716123324533493622760275968000 : Nat) := by decide +kernel
  have hInt83 : ((101874592272 : Int)-1) * 1298716123324533493622760275968000 < (120331765665335953601575575065381 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (120331765665335953601575575065381 : Int) * 1099511627776 ≤ (101874592272 : Int) * 1298716123324533493622760275968000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P08AtanValue.hi))) = N3.frac (101874592272) 1099511627776 := root129_rup_cert (101874592272 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G026082P08.g.lo = N3.frac (25468648067) (274877906944) := by simp only [q11EdgeS005G026082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (101874592268 : Int) * 274877906944 = (25468648067 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P08AtanValue.lo))) = q11EdgeS005G026082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G026082P08.g.hi = N3.frac (6367162017) (68719476736) := by simp only [q11EdgeS005G026082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (101874592272 : Int) * 68719476736 = (6367162017 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P08AtanValue.hi))) = q11EdgeS005G026082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G026082P08.l.lo = N3.frac (157311238783) (549755813888) := by simp only [q11EdgeS005G026082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (157311238783 : Int) * 549755813888 = (157311238783 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P08LogValue.lo) = q11EdgeS005G026082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G026082P08.l.hi = N3.frac (314622477567) (1099511627776) := by simp only [q11EdgeS005G026082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (314622477567 : Int) * 1099511627776 = (314622477567 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P08LogValue.hi) = q11EdgeS005G026082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G026082P08.a.lo = N3.frac (-1114033755269) (1099511627776) := by simp only [q11EdgeS005G026082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1114033755269 : Int) * 1099511627776 = (-1114033755269 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G026082P08AtanValue.lo = q11EdgeS005G026082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G026082P08.a.hi = N3.frac (-1114033755267) (1099511627776) := by simp only [q11EdgeS005G026082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1114033755267 : Int) * 1099511627776 = (-1114033755267 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G026082P08AtanValue.hi = q11EdgeS005G026082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G026082P08_exact : edge (q11EdgeS005G026082X - pinnedEdge 8) q11EdgeS005G026082Y = q11EdgeS005G026082P08 := by
  rw [q11EdgeS005G026082P08U_exact]
  exact q11EdgeS005G026082P08AtU_exact

end Li2Lean.P0.Q11Data
end
