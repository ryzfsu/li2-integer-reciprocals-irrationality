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

def q11EdgeS005G026082P00U : Rat := ((-1531314083949501802161 : Rat) / 11811754332707400805000)
def q11EdgeS005G026082P00LogArgument : Rat := ((71578542693890702554743216939032986784269921 : Rat) / 139517540416232055270338490418914648025000000)
def q11EdgeS005G026082P00AtanArgument : Rat := ((-1531314083949501802161 : Rat) / 8320674243725000000000)
theorem q11EdgeS005G026082P00U_exact : q11EdgeS005G026082X - pinnedEdge 0 = q11EdgeS005G026082P00U := by
  have hBridge1 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1421624499227348399089 : Int) * 32 - (8 : Int) * 11811754332707400805000) * (11811754332707400805000 : Int) = (-1531314083949501802161 : Int) * 11811754332707400805000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082X - pinnedEdge 0) = N3.frac (-1531314083949501802161) (11811754332707400805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G026082P00U = N3.frac (-1531314083949501802161) (11811754332707400805000) := by simp only [q11EdgeS005G026082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1531314083949501802161 : Int) * 11811754332707400805000 = (-1531314083949501802161 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G026082X - pinnedEdge 0) = q11EdgeS005G026082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G026082P00LogArgument_exact : q11EdgeS005G026082P00U ^ 2 + q11EdgeS005G026082Y ^ 2 = q11EdgeS005G026082P00LogArgument := by
  have hBridge1 : q11EdgeS005G026082P00U = N3.frac (-1531314083949501802161) (11811754332707400805000) := by simp only [q11EdgeS005G026082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1531314083949501802161 : Int) * (-1531314083949501802161 : Int) * (139517540416232055270338490418914648025000000 : Int) = (2344922823702101852867591939032986784269921 : Int) * 11811754332707400805000 * 11811754332707400805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P00U * q11EdgeS005G026082P00U) = N3.frac (2344922823702101852867591939032986784269921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P00U ^ 2) = (q11EdgeS005G026082P00U * q11EdgeS005G026082P00U) := pow_two q11EdgeS005G026082P00U
  have hBridge8 : (q11EdgeS005G026082P00U ^ 2) = N3.frac (2344922823702101852867591939032986784269921) (139517540416232055270338490418914648025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2344922823702101852867591939032986784269921 : Int) * 5580701616649282210813539616756585921 + (2769344794807544028075025000000000000 : Int) * 139517540416232055270338490418914648025000000) * (139517540416232055270338490418914648025000000 : Int) = (71578542693890702554743216939032986784269921 : Int) * 139517540416232055270338490418914648025000000 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G026082P00U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = N3.frac (71578542693890702554743216939032986784269921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082P00LogArgument = N3.frac (71578542693890702554743216939032986784269921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71578542693890702554743216939032986784269921 : Int) * 139517540416232055270338490418914648025000000 = (71578542693890702554743216939032986784269921 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G026082P00U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = q11EdgeS005G026082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G026082P00AtanArgument_exact : q11EdgeS005G026082P00U / q11EdgeS005G026082Y = q11EdgeS005G026082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G026082P00U = N3.frac (-1531314083949501802161) (11811754332707400805000) := by simp only [q11EdgeS005G026082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1664134848745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1531314083949501802161 : Int) * 2362350866541480161 * (8320674243725000000000 : Int) = (-1531314083949501802161 : Int) * 11811754332707400805000 * (1664134848745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P00U / q11EdgeS005G026082Y) = N3.frac (-1531314083949501802161) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G026082P00AtanArgument = N3.frac (-1531314083949501802161) (8320674243725000000000) := by simp only [q11EdgeS005G026082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1531314083949501802161 : Int) * 8320674243725000000000 = (-1531314083949501802161 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P00U / q11EdgeS005G026082Y) = q11EdgeS005G026082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G026082P00LogK : Int := -1
def q11EdgeS005G026082P00LogDown : Rat := ((282048550155 : Rat) / 274877906944)
def q11EdgeS005G026082P00LogUp : Rat := ((1128194200621 : Rat) / 1099511627776)
def q11EdgeS005G026082P00LogY : Rat := ((7170643211 : Rat) / 556926457099)
theorem q11EdgeS005G026082P00LogK_exact : logRed q11EdgeS005G026082P00LogArgument = q11EdgeS005G026082P00LogK := by
  have hBridge1 : q11EdgeS005G026082P00LogArgument = N3.frac (71578542693890702554743216939032986784269921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139517540416232055270338490418914648025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (27380760034082540726077280677265677645808481 : Int) * 71578542693890702554743216939032986784269921 + (-14047516142011440813305079726233027375285975 : Int) * 139517540416232055270338490418914648025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G026082P00LogArgument.num = (71578542693890702554743216939032986784269921 : Int) ∧ q11EdgeS005G026082P00LogArgument.den = (139517540416232055270338490418914648025000000 : Nat) := N3.canonical hInt2 (27380760034082540726077280677265677645808481) (-14047516142011440813305079726233027375285975) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 71578542693890702554743216939032986784269921 := by decide +kernel
  have hInt6 : (71578542693890702554743216939032986784269921 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 71578542693890702554743216939032986784269921 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 139517540416232055270338490418914648025000000 := by decide +kernel
  have hInt9 : (139517540416232055270338490418914648025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 139517540416232055270338490418914648025000000 = 146 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (69758770208116027635169245209457324012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (71578542693890702554743216939032986784269921 : Int) * 2 * (69758770208116027635169245209457324012500000 : Int) = (71578542693890702554743216939032986784269921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G026082P00LogArgument / pow2z (-1 : Int)) = N3.frac (71578542693890702554743216939032986784269921) (69758770208116027635169245209457324012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (69758770208116027635169245209457324012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (71578542693890702554743216939032986784269921 : Int) * 3 ≤ (4 : Int) * 69758770208116027635169245209457324012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G026082P00LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (69758770208116027635169245209457324012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 69758770208116027635169245209457324012500000 ≤ (71578542693890702554743216939032986784269921 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G026082P00LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (145 : Int) - 146 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G026082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G026082P00LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 71578542693890702554743216939032986784269921 : Int) - (Nat.log2 139517540416232055270338490418914648025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G026082P00LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G026082P00LogDown_exact : rdn (q11EdgeS005G026082P00LogArgument / pow2z q11EdgeS005G026082P00LogK) = q11EdgeS005G026082P00LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G026082P00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G026082P00LogK]
  have hBridge9 : pow2z q11EdgeS005G026082P00LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G026082P00LogArgument = N3.frac (71578542693890702554743216939032986784269921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (69758770208116027635169245209457324012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (71578542693890702554743216939032986784269921 : Int) * 2 * (69758770208116027635169245209457324012500000 : Int) = (71578542693890702554743216939032986784269921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082P00LogArgument / pow2z q11EdgeS005G026082P00LogK) = N3.frac (71578542693890702554743216939032986784269921) (69758770208116027635169245209457324012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (69758770208116027635169245209457324012500000 : Nat) := by decide +kernel
  have hInt18 : (1128194200620 : Int) * 69758770208116027635169245209457324012500000 ≤ (71578542693890702554743216939032986784269921 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (71578542693890702554743216939032986784269921 : Int) * 1099511627776 < ((1128194200620 : Int)+1) * 69758770208116027635169245209457324012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G026082P00LogArgument / pow2z q11EdgeS005G026082P00LogK)) = N3.frac (1128194200620) 1099511627776 := root129_rdn_cert (1128194200620 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G026082P00LogDown = N3.frac (282048550155) (274877906944) := by simp only [q11EdgeS005G026082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1128194200620 : Int) * 274877906944 = (282048550155 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G026082P00LogArgument / pow2z q11EdgeS005G026082P00LogK)) = q11EdgeS005G026082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G026082P00LogUp_exact : rup (q11EdgeS005G026082P00LogArgument / pow2z q11EdgeS005G026082P00LogK) = q11EdgeS005G026082P00LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G026082P00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G026082P00LogK]
  have hBridge16 : pow2z q11EdgeS005G026082P00LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G026082P00LogArgument = N3.frac (71578542693890702554743216939032986784269921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (69758770208116027635169245209457324012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (71578542693890702554743216939032986784269921 : Int) * 2 * (69758770208116027635169245209457324012500000 : Int) = (71578542693890702554743216939032986784269921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G026082P00LogArgument / pow2z q11EdgeS005G026082P00LogK) = N3.frac (71578542693890702554743216939032986784269921) (69758770208116027635169245209457324012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (69758770208116027635169245209457324012500000 : Nat) := by decide +kernel
  have hInt25 : ((1128194200621 : Int)-1) * 69758770208116027635169245209457324012500000 < (71578542693890702554743216939032986784269921 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (71578542693890702554743216939032986784269921 : Int) * 1099511627776 ≤ (1128194200621 : Int) * 69758770208116027635169245209457324012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G026082P00LogArgument / pow2z q11EdgeS005G026082P00LogK)) = N3.frac (1128194200621) 1099511627776 := root129_rup_cert (1128194200621 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G026082P00LogUp = N3.frac (1128194200621) (1099511627776) := by simp only [q11EdgeS005G026082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1128194200621 : Int) * 1099511627776 = (1128194200621 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G026082P00LogArgument / pow2z q11EdgeS005G026082P00LogK)) = q11EdgeS005G026082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G026082P00LogY_exact : logCoordinate q11EdgeS005G026082P00LogDown = q11EdgeS005G026082P00LogY := by
  have hBridge1 : q11EdgeS005G026082P00LogDown = N3.frac (282048550155) (274877906944) := by simp only [q11EdgeS005G026082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((282048550155 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (7170643211 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082P00LogDown - (1 : Rat)) = N3.frac (7170643211) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((282048550155 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (556926457099 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082P00LogDown + (1 : Rat)) = N3.frac (556926457099) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7170643211 : Int) * 274877906944 * (556926457099 : Int) = (7170643211 : Int) * 274877906944 * (556926457099 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G026082P00LogDown - (1 : Rat)) / (q11EdgeS005G026082P00LogDown + (1 : Rat))) = N3.frac (7170643211) (556926457099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G026082P00LogDown = ((q11EdgeS005G026082P00LogDown - (1 : Rat)) / (q11EdgeS005G026082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G026082P00LogDown = N3.frac (7170643211) (556926457099) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G026082P00LogY = N3.frac (7170643211) (556926457099) := by simp only [q11EdgeS005G026082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7170643211 : Int) * 556926457099 = (7170643211 : Int) * 556926457099 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G026082P00LogDown = q11EdgeS005G026082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G026082P00LogH0 : Rat := ((9947311931770541990210428804399309366230823965122350937867114063038799054653529881998164813075414406445799497608735577228 : Rat) / 9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465)
def q11EdgeS005G026082P00LogH1 : Rat := ((10690745294797604491335417416785856579222977280595393170882784264009435400297642988692886534003203 : Rat) / 32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465)
def q11EdgeS005G026082P00LogH2 : Rat := ((20681010836103377483411697596501728828600300677249585551013161857289416288 : Rat) / 103392809743247515106619386071328530302473502704853413826921755161966644465)
def q11EdgeS005G026082P00LogH3 : Rat := ((9525386227792154233324418698574462444749542647999 : Rat) / 66669106343791411739404777733344769761049693699493)
def q11EdgeS005G026082P00LogH4 : Rat := ((3412300627901822305968500 : Rat) / 30706540783067584462084299)
def q11EdgeS005G026082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P00LogP1 : Rat := ((51418124059460390521 : Rat) / 310167078616844287495801)
def q11EdgeS005G026082P00LogP2 : Rat := ((2643823481794059469329943248909826651441 : Rat) / 96203616657707664847625941895158397923592631601)
def q11EdgeS005G026082P00LogP3 : Rat := ((135940443778201468953445928629664779361243916893095607390761 : Rat) / 29839194731095963955734310554495968341262194142814838045287663827407401)
def q11EdgeS005G026082P00LogP4 : Rat := ((6989802602885663502280337036563005788606442679193748915472599376408342907376481 : Rat) / 9255135858023167691094781650757314643831468732215699437196438424060932104948756341660503823201)
def q11EdgeS005G026082P00LogP5 : Rat := ((359402537386314196214808485865574579664820036689799055842097465274507828442225558376730091830736601 : Rat) / 2870638451285046463070014763101954171398379979855716596174136896442918540239045770147167114524082996512814358733879001)
def q11EdgeS005G026082P00LogP6 : Rat := ((18479804254614354471161898110227093641245368301121262055132891886958539358779552541830349363731855660824314126548159121 : Rat) / 890377542200265136685635522548067750494221911009167949994100079375235183244428418580936906705480499371054742065856362576340764990733229574801)
theorem q11EdgeS005G026082P00LogH6_exact : hsum (q11EdgeS005G026082P00LogY ^ 2) 6 0 = q11EdgeS005G026082P00LogH6 := by
  have hBridge1 : q11EdgeS005G026082P00LogY = N3.frac (7170643211) (556926457099) := by simp only [q11EdgeS005G026082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7170643211 : Int) * (7170643211 : Int) * (310167078616844287495801 : Int) = (51418124059460390521 : Int) * 556926457099 * 556926457099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) = N3.frac (51418124059460390521) (310167078616844287495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P00LogY ^ 2) = (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) := pow_two q11EdgeS005G026082P00LogY
  have hBridge8 : (q11EdgeS005G026082P00LogY ^ 2) = N3.frac (51418124059460390521) (310167078616844287495801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G026082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G026082P00LogH5_exact : hsum (q11EdgeS005G026082P00LogY ^ 2) 5 1 = q11EdgeS005G026082P00LogH5 := by
  have hBridge1 : q11EdgeS005G026082P00LogY = N3.frac (7170643211) (556926457099) := by simp only [q11EdgeS005G026082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7170643211 : Int) * (7170643211 : Int) * (310167078616844287495801 : Int) = (51418124059460390521 : Int) * 556926457099 * 556926457099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) = N3.frac (51418124059460390521) (310167078616844287495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P00LogY ^ 2) = (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) := pow_two q11EdgeS005G026082P00LogY
  have hBridge8 : (q11EdgeS005G026082P00LogY ^ 2) = N3.frac (51418124059460390521) (310167078616844287495801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51418124059460390521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 310167078616844287495801 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH6)) = q11EdgeS005G026082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P00LogY ^ 2) 5 0 q11EdgeS005G026082P00LogH6 q11EdgeS005G026082P00LogH5 q11EdgeS005G026082P00LogH6_exact hBridge32
theorem q11EdgeS005G026082P00LogH4_exact : hsum (q11EdgeS005G026082P00LogY ^ 2) 4 2 = q11EdgeS005G026082P00LogH4 := by
  have hBridge1 : q11EdgeS005G026082P00LogY = N3.frac (7170643211) (556926457099) := by simp only [q11EdgeS005G026082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7170643211 : Int) * (7170643211 : Int) * (310167078616844287495801 : Int) = (51418124059460390521 : Int) * 556926457099 * 556926457099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) = N3.frac (51418124059460390521) (310167078616844287495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P00LogY ^ 2) = (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) := pow_two q11EdgeS005G026082P00LogY
  have hBridge8 : (q11EdgeS005G026082P00LogY ^ 2) = N3.frac (51418124059460390521) (310167078616844287495801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P00LogH4 = N3.frac (3412300627901822305968500) (30706540783067584462084299) := by simp only [q11EdgeS005G026082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3411837864785287162453811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51418124059460390521 : Int) * (1 : Int) * (3411837864785287162453811 : Int) = (51418124059460390521 : Int) * 310167078616844287495801 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH5) = N3.frac (51418124059460390521) (3411837864785287162453811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3411837864785287162453811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30706540783067584462084299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3411837864785287162453811 + (51418124059460390521 : Int) * 9) * (30706540783067584462084299 : Int) = (3412300627901822305968500 : Int) * 9 * 3411837864785287162453811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH5)) = N3.frac (3412300627901822305968500) (30706540783067584462084299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30706540783067584462084299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30706540783067584462084299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3412300627901822305968500 : Int) * 30706540783067584462084299 = (3412300627901822305968500 : Int) * 30706540783067584462084299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH5)) = q11EdgeS005G026082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P00LogY ^ 2) 4 1 q11EdgeS005G026082P00LogH5 q11EdgeS005G026082P00LogH4 q11EdgeS005G026082P00LogH5_exact hBridge32
theorem q11EdgeS005G026082P00LogH3_exact : hsum (q11EdgeS005G026082P00LogY ^ 2) 3 3 = q11EdgeS005G026082P00LogH3 := by
  have hBridge1 : q11EdgeS005G026082P00LogY = N3.frac (7170643211) (556926457099) := by simp only [q11EdgeS005G026082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7170643211 : Int) * (7170643211 : Int) * (310167078616844287495801 : Int) = (51418124059460390521 : Int) * 556926457099 * 556926457099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) = N3.frac (51418124059460390521) (310167078616844287495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P00LogY ^ 2) = (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) := pow_two q11EdgeS005G026082P00LogY
  have hBridge8 : (q11EdgeS005G026082P00LogY ^ 2) = N3.frac (51418124059460390521) (310167078616844287495801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P00LogH3 = N3.frac (9525386227792154233324418698574462444749542647999) (66669106343791411739404777733344769761049693699493) := by simp only [q11EdgeS005G026082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P00LogH4 = N3.frac (3412300627901822305968500) (30706540783067584462084299) := by simp only [q11EdgeS005G026082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30706540783067584462084299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9524158049113058819914968247620681394435670528499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51418124059460390521 : Int) * (3412300627901822305968500 : Int) * (9524158049113058819914968247620681394435670528499 : Int) = (175454097013630487064350136254435759124588500 : Int) * 310167078616844287495801 * 30706540783067584462084299 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH4) = N3.frac (175454097013630487064350136254435759124588500) (9524158049113058819914968247620681394435670528499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9524158049113058819914968247620681394435670528499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (66669106343791411739404777733344769761049693699493 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9524158049113058819914968247620681394435670528499 + (175454097013630487064350136254435759124588500 : Int) * 7) * (66669106343791411739404777733344769761049693699493 : Int) = (9525386227792154233324418698574462444749542647999 : Int) * 7 * 9524158049113058819914968247620681394435670528499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH4)) = N3.frac (9525386227792154233324418698574462444749542647999) (66669106343791411739404777733344769761049693699493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66669106343791411739404777733344769761049693699493 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (66669106343791411739404777733344769761049693699493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9525386227792154233324418698574462444749542647999 : Int) * 66669106343791411739404777733344769761049693699493 = (9525386227792154233324418698574462444749542647999 : Int) * 66669106343791411739404777733344769761049693699493 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH4)) = q11EdgeS005G026082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P00LogY ^ 2) 3 2 q11EdgeS005G026082P00LogH4 q11EdgeS005G026082P00LogH3 q11EdgeS005G026082P00LogH4_exact hBridge32
theorem q11EdgeS005G026082P00LogH2_exact : hsum (q11EdgeS005G026082P00LogY ^ 2) 2 4 = q11EdgeS005G026082P00LogH2 := by
  have hBridge1 : q11EdgeS005G026082P00LogY = N3.frac (7170643211) (556926457099) := by simp only [q11EdgeS005G026082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7170643211 : Int) * (7170643211 : Int) * (310167078616844287495801 : Int) = (51418124059460390521 : Int) * 556926457099 * 556926457099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) = N3.frac (51418124059460390521) (310167078616844287495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P00LogY ^ 2) = (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) := pow_two q11EdgeS005G026082P00LogY
  have hBridge8 : (q11EdgeS005G026082P00LogY ^ 2) = N3.frac (51418124059460390521) (310167078616844287495801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P00LogH2 = N3.frac (20681010836103377483411697596501728828600300677249585551013161857289416288) (103392809743247515106619386071328530302473502704853413826921755161966644465) := by simp only [q11EdgeS005G026082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P00LogH3 = N3.frac (9525386227792154233324418698574462444749542647999) (66669106343791411739404777733344769761049693699493) := by simp only [q11EdgeS005G026082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (66669106343791411739404777733344769761049693699493 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20678561948649503021323877214265706060494700540970682765384351032393328893 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51418124059460390521 : Int) * (9525386227792154233324418698574462444749542647999 : Int) * (20678561948649503021323877214265706060494700540970682765384351032393328893 : Int) = (489777490774892417564076447204553621120027255780557125762164979217479 : Int) * 310167078616844287495801 * 66669106343791411739404777733344769761049693699493 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH3) = N3.frac (489777490774892417564076447204553621120027255780557125762164979217479) (20678561948649503021323877214265706060494700540970682765384351032393328893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20678561948649503021323877214265706060494700540970682765384351032393328893 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (103392809743247515106619386071328530302473502704853413826921755161966644465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20678561948649503021323877214265706060494700540970682765384351032393328893 + (489777490774892417564076447204553621120027255780557125762164979217479 : Int) * 5) * (103392809743247515106619386071328530302473502704853413826921755161966644465 : Int) = (20681010836103377483411697596501728828600300677249585551013161857289416288 : Int) * 5 * 20678561948649503021323877214265706060494700540970682765384351032393328893 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH3)) = N3.frac (20681010836103377483411697596501728828600300677249585551013161857289416288) (103392809743247515106619386071328530302473502704853413826921755161966644465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103392809743247515106619386071328530302473502704853413826921755161966644465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (103392809743247515106619386071328530302473502704853413826921755161966644465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20681010836103377483411697596501728828600300677249585551013161857289416288 : Int) * 103392809743247515106619386071328530302473502704853413826921755161966644465 = (20681010836103377483411697596501728828600300677249585551013161857289416288 : Int) * 103392809743247515106619386071328530302473502704853413826921755161966644465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH3)) = q11EdgeS005G026082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P00LogY ^ 2) 2 3 q11EdgeS005G026082P00LogH3 q11EdgeS005G026082P00LogH2 q11EdgeS005G026082P00LogH3_exact hBridge32
theorem q11EdgeS005G026082P00LogH1_exact : hsum (q11EdgeS005G026082P00LogY ^ 2) 1 5 = q11EdgeS005G026082P00LogH1 := by
  have hBridge1 : q11EdgeS005G026082P00LogY = N3.frac (7170643211) (556926457099) := by simp only [q11EdgeS005G026082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7170643211 : Int) * (7170643211 : Int) * (310167078616844287495801 : Int) = (51418124059460390521 : Int) * 556926457099 * 556926457099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) = N3.frac (51418124059460390521) (310167078616844287495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P00LogY ^ 2) = (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) := pow_two q11EdgeS005G026082P00LogY
  have hBridge8 : (q11EdgeS005G026082P00LogY ^ 2) = N3.frac (51418124059460390521) (310167078616844287495801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P00LogH1 = N3.frac (10690745294797604491335417416785856579222977280595393170882784264009435400297642988692886534003203) (32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465) := by simp only [q11EdgeS005G026082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P00LogH2 = N3.frac (20681010836103377483411697596501728828600300677249585551013161857289416288) (103392809743247515106619386071328530302473502704853413826921755161966644465) := by simp only [q11EdgeS005G026082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (103392809743247515106619386071328530302473502704853413826921755161966644465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51418124059460390521 : Int) * (20681010836103377483411697596501728828600300677249585551013161857289416288 : Int) * (32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465 : Int) = (1063378780845808120944610161158165597630894886260320920897884219058819081829414075004618206048 : Int) * 310167078616844287495801 * 103392809743247515106619386071328530302473502704853413826921755161966644465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH2) = N3.frac (1063378780845808120944610161158165597630894886260320920897884219058819081829414075004618206048) (32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465 + (1063378780845808120944610161158165597630894886260320920897884219058819081829414075004618206048 : Int) * 3) * (32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465 : Int) = (10690745294797604491335417416785856579222977280595393170882784264009435400297642988692886534003203 : Int) * 3 * 32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH2)) = N3.frac (10690745294797604491335417416785856579222977280595393170882784264009435400297642988692886534003203) (32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10690745294797604491335417416785856579222977280595393170882784264009435400297642988692886534003203 : Int) * 32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465 = (10690745294797604491335417416785856579222977280595393170882784264009435400297642988692886534003203 : Int) * 32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH2)) = q11EdgeS005G026082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P00LogY ^ 2) 1 4 q11EdgeS005G026082P00LogH2 q11EdgeS005G026082P00LogH1 q11EdgeS005G026082P00LogH2_exact hBridge32
theorem q11EdgeS005G026082P00LogH0_exact : hsum (q11EdgeS005G026082P00LogY ^ 2) 0 6 = q11EdgeS005G026082P00LogH0 := by
  have hBridge1 : q11EdgeS005G026082P00LogY = N3.frac (7170643211) (556926457099) := by simp only [q11EdgeS005G026082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7170643211 : Int) * (7170643211 : Int) * (310167078616844287495801 : Int) = (51418124059460390521 : Int) * 556926457099 * 556926457099 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) = N3.frac (51418124059460390521) (310167078616844287495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P00LogY ^ 2) = (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) := pow_two q11EdgeS005G026082P00LogY
  have hBridge8 : (q11EdgeS005G026082P00LogY ^ 2) = N3.frac (51418124059460390521) (310167078616844287495801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082P00LogH0 = N3.frac (9947311931770541990210428804399309366230823965122350937867114063038799054653529881998164813075414406445799497608735577228) (9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465) := by simp only [q11EdgeS005G026082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082P00LogH1 = N3.frac (10690745294797604491335417416785856579222977280595393170882784264009435400297642988692886534003203) (32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465) := by simp only [q11EdgeS005G026082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (51418124059460390521 : Int) * (10690745294797604491335417416785856579222977280595393170882784264009435400297642988692886534003203 : Int) * (9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465 : Int) = (549698067855995672827650251038162335437334922292932123729716864086312725236288438230761249466823528897744595844838763 : Int) * 310167078616844287495801 * 32069045748050276049643418419874095240876039157127398549885659139371129743647440723853645747391465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH1) = N3.frac (549698067855995672827650251038162335437334922292932123729716864086312725236288438230761249466823528897744595844838763) (9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465 + (549698067855995672827650251038162335437334922292932123729716864086312725236288438230761249466823528897744595844838763 : Int) * 1) * (9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465 : Int) = (9947311931770541990210428804399309366230823965122350937867114063038799054653529881998164813075414406445799497608735577228 : Int) * 1 * 9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH1)) = N3.frac (9947311931770541990210428804399309366230823965122350937867114063038799054653529881998164813075414406445799497608735577228) (9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9947311931770541990210428804399309366230823965122350937867114063038799054653529881998164813075414406445799497608735577228 : Int) * 9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465 = (9947311931770541990210428804399309366230823965122350937867114063038799054653529881998164813075414406445799497608735577228 : Int) * 9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082P00LogY ^ 2) * q11EdgeS005G026082P00LogH1)) = q11EdgeS005G026082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082P00LogY ^ 2) 0 5 q11EdgeS005G026082P00LogH1 q11EdgeS005G026082P00LogH0 q11EdgeS005G026082P00LogH1_exact hBridge32
theorem q11EdgeS005G026082P00LogP0_exact : (q11EdgeS005G026082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P00LogP0 := by
  have hBridge1 : q11EdgeS005G026082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G026082P00LogP1_exact : (q11EdgeS005G026082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P00LogP1 := by
  have hBridge1 : q11EdgeS005G026082P00LogP1 = N3.frac (51418124059460390521) (310167078616844287495801) := by simp only [q11EdgeS005G026082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P00LogY = N3.frac (7170643211) (556926457099) := by simp only [q11EdgeS005G026082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7170643211 : Int) * (7170643211 : Int) * (310167078616844287495801 : Int) = (51418124059460390521 : Int) * 556926457099 * 556926457099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) = N3.frac (51418124059460390521) (310167078616844287495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P00LogY ^ 2) = (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) := pow_two q11EdgeS005G026082P00LogY
  have hBridge10 : (q11EdgeS005G026082P00LogY ^ 2) = N3.frac (51418124059460390521) (310167078616844287495801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (51418124059460390521 : Int) * (310167078616844287495801 : Int) = (51418124059460390521 : Int) * 1 * 310167078616844287495801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P00LogP0 * (q11EdgeS005G026082P00LogY ^ 2)) = N3.frac (51418124059460390521) (310167078616844287495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (51418124059460390521 : Int) * 310167078616844287495801 = (51418124059460390521 : Int) * 310167078616844287495801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P00LogP0 * (q11EdgeS005G026082P00LogY ^ 2)) = q11EdgeS005G026082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P00LogY ^ 2) 0 q11EdgeS005G026082P00LogP0 q11EdgeS005G026082P00LogP1 q11EdgeS005G026082P00LogP0_exact hBridge19
theorem q11EdgeS005G026082P00LogP2_exact : (q11EdgeS005G026082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P00LogP2 := by
  have hBridge1 : q11EdgeS005G026082P00LogP2 = N3.frac (2643823481794059469329943248909826651441) (96203616657707664847625941895158397923592631601) := by simp only [q11EdgeS005G026082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P00LogP1 = N3.frac (51418124059460390521) (310167078616844287495801) := by simp only [q11EdgeS005G026082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P00LogY = N3.frac (7170643211) (556926457099) := by simp only [q11EdgeS005G026082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7170643211 : Int) * (7170643211 : Int) * (310167078616844287495801 : Int) = (51418124059460390521 : Int) * 556926457099 * 556926457099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) = N3.frac (51418124059460390521) (310167078616844287495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P00LogY ^ 2) = (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) := pow_two q11EdgeS005G026082P00LogY
  have hBridge10 : (q11EdgeS005G026082P00LogY ^ 2) = N3.frac (51418124059460390521) (310167078616844287495801) := hBridge9.trans hBridge8
  have hInt11 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (96203616657707664847625941895158397923592631601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (51418124059460390521 : Int) * (51418124059460390521 : Int) * (96203616657707664847625941895158397923592631601 : Int) = (2643823481794059469329943248909826651441 : Int) * 310167078616844287495801 * 310167078616844287495801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P00LogP1 * (q11EdgeS005G026082P00LogY ^ 2)) = N3.frac (2643823481794059469329943248909826651441) (96203616657707664847625941895158397923592631601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96203616657707664847625941895158397923592631601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (96203616657707664847625941895158397923592631601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2643823481794059469329943248909826651441 : Int) * 96203616657707664847625941895158397923592631601 = (2643823481794059469329943248909826651441 : Int) * 96203616657707664847625941895158397923592631601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P00LogP1 * (q11EdgeS005G026082P00LogY ^ 2)) = q11EdgeS005G026082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P00LogY ^ 2) 1 q11EdgeS005G026082P00LogP1 q11EdgeS005G026082P00LogP2 q11EdgeS005G026082P00LogP1_exact hBridge19
theorem q11EdgeS005G026082P00LogP3_exact : (q11EdgeS005G026082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P00LogP3 := by
  have hBridge1 : q11EdgeS005G026082P00LogP3 = N3.frac (135940443778201468953445928629664779361243916893095607390761) (29839194731095963955734310554495968341262194142814838045287663827407401) := by simp only [q11EdgeS005G026082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P00LogP2 = N3.frac (2643823481794059469329943248909826651441) (96203616657707664847625941895158397923592631601) := by simp only [q11EdgeS005G026082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P00LogY = N3.frac (7170643211) (556926457099) := by simp only [q11EdgeS005G026082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7170643211 : Int) * (7170643211 : Int) * (310167078616844287495801 : Int) = (51418124059460390521 : Int) * 556926457099 * 556926457099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) = N3.frac (51418124059460390521) (310167078616844287495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P00LogY ^ 2) = (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) := pow_two q11EdgeS005G026082P00LogY
  have hBridge10 : (q11EdgeS005G026082P00LogY ^ 2) = N3.frac (51418124059460390521) (310167078616844287495801) := hBridge9.trans hBridge8
  have hInt11 : (96203616657707664847625941895158397923592631601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (29839194731095963955734310554495968341262194142814838045287663827407401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2643823481794059469329943248909826651441 : Int) * (51418124059460390521 : Int) * (29839194731095963955734310554495968341262194142814838045287663827407401 : Int) = (135940443778201468953445928629664779361243916893095607390761 : Int) * 96203616657707664847625941895158397923592631601 * 310167078616844287495801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P00LogP2 * (q11EdgeS005G026082P00LogY ^ 2)) = N3.frac (135940443778201468953445928629664779361243916893095607390761) (29839194731095963955734310554495968341262194142814838045287663827407401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29839194731095963955734310554495968341262194142814838045287663827407401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (29839194731095963955734310554495968341262194142814838045287663827407401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (135940443778201468953445928629664779361243916893095607390761 : Int) * 29839194731095963955734310554495968341262194142814838045287663827407401 = (135940443778201468953445928629664779361243916893095607390761 : Int) * 29839194731095963955734310554495968341262194142814838045287663827407401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P00LogP2 * (q11EdgeS005G026082P00LogY ^ 2)) = q11EdgeS005G026082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P00LogY ^ 2) 2 q11EdgeS005G026082P00LogP2 q11EdgeS005G026082P00LogP3 q11EdgeS005G026082P00LogP2_exact hBridge19
theorem q11EdgeS005G026082P00LogP4_exact : (q11EdgeS005G026082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P00LogP4 := by
  have hBridge1 : q11EdgeS005G026082P00LogP4 = N3.frac (6989802602885663502280337036563005788606442679193748915472599376408342907376481) (9255135858023167691094781650757314643831468732215699437196438424060932104948756341660503823201) := by simp only [q11EdgeS005G026082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P00LogP3 = N3.frac (135940443778201468953445928629664779361243916893095607390761) (29839194731095963955734310554495968341262194142814838045287663827407401) := by simp only [q11EdgeS005G026082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P00LogY = N3.frac (7170643211) (556926457099) := by simp only [q11EdgeS005G026082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7170643211 : Int) * (7170643211 : Int) * (310167078616844287495801 : Int) = (51418124059460390521 : Int) * 556926457099 * 556926457099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) = N3.frac (51418124059460390521) (310167078616844287495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P00LogY ^ 2) = (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) := pow_two q11EdgeS005G026082P00LogY
  have hBridge10 : (q11EdgeS005G026082P00LogY ^ 2) = N3.frac (51418124059460390521) (310167078616844287495801) := hBridge9.trans hBridge8
  have hInt11 : (29839194731095963955734310554495968341262194142814838045287663827407401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9255135858023167691094781650757314643831468732215699437196438424060932104948756341660503823201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (135940443778201468953445928629664779361243916893095607390761 : Int) * (51418124059460390521 : Int) * (9255135858023167691094781650757314643831468732215699437196438424060932104948756341660503823201 : Int) = (6989802602885663502280337036563005788606442679193748915472599376408342907376481 : Int) * 29839194731095963955734310554495968341262194142814838045287663827407401 * 310167078616844287495801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P00LogP3 * (q11EdgeS005G026082P00LogY ^ 2)) = N3.frac (6989802602885663502280337036563005788606442679193748915472599376408342907376481) (9255135858023167691094781650757314643831468732215699437196438424060932104948756341660503823201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9255135858023167691094781650757314643831468732215699437196438424060932104948756341660503823201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9255135858023167691094781650757314643831468732215699437196438424060932104948756341660503823201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6989802602885663502280337036563005788606442679193748915472599376408342907376481 : Int) * 9255135858023167691094781650757314643831468732215699437196438424060932104948756341660503823201 = (6989802602885663502280337036563005788606442679193748915472599376408342907376481 : Int) * 9255135858023167691094781650757314643831468732215699437196438424060932104948756341660503823201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P00LogP3 * (q11EdgeS005G026082P00LogY ^ 2)) = q11EdgeS005G026082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P00LogY ^ 2) 3 q11EdgeS005G026082P00LogP3 q11EdgeS005G026082P00LogP4 q11EdgeS005G026082P00LogP3_exact hBridge19
theorem q11EdgeS005G026082P00LogP5_exact : (q11EdgeS005G026082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P00LogP5 := by
  have hBridge1 : q11EdgeS005G026082P00LogP5 = N3.frac (359402537386314196214808485865574579664820036689799055842097465274507828442225558376730091830736601) (2870638451285046463070014763101954171398379979855716596174136896442918540239045770147167114524082996512814358733879001) := by simp only [q11EdgeS005G026082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P00LogP4 = N3.frac (6989802602885663502280337036563005788606442679193748915472599376408342907376481) (9255135858023167691094781650757314643831468732215699437196438424060932104948756341660503823201) := by simp only [q11EdgeS005G026082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P00LogY = N3.frac (7170643211) (556926457099) := by simp only [q11EdgeS005G026082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7170643211 : Int) * (7170643211 : Int) * (310167078616844287495801 : Int) = (51418124059460390521 : Int) * 556926457099 * 556926457099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) = N3.frac (51418124059460390521) (310167078616844287495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P00LogY ^ 2) = (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) := pow_two q11EdgeS005G026082P00LogY
  have hBridge10 : (q11EdgeS005G026082P00LogY ^ 2) = N3.frac (51418124059460390521) (310167078616844287495801) := hBridge9.trans hBridge8
  have hInt11 : (9255135858023167691094781650757314643831468732215699437196438424060932104948756341660503823201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2870638451285046463070014763101954171398379979855716596174136896442918540239045770147167114524082996512814358733879001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6989802602885663502280337036563005788606442679193748915472599376408342907376481 : Int) * (51418124059460390521 : Int) * (2870638451285046463070014763101954171398379979855716596174136896442918540239045770147167114524082996512814358733879001 : Int) = (359402537386314196214808485865574579664820036689799055842097465274507828442225558376730091830736601 : Int) * 9255135858023167691094781650757314643831468732215699437196438424060932104948756341660503823201 * 310167078616844287495801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P00LogP4 * (q11EdgeS005G026082P00LogY ^ 2)) = N3.frac (359402537386314196214808485865574579664820036689799055842097465274507828442225558376730091830736601) (2870638451285046463070014763101954171398379979855716596174136896442918540239045770147167114524082996512814358733879001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2870638451285046463070014763101954171398379979855716596174136896442918540239045770147167114524082996512814358733879001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2870638451285046463070014763101954171398379979855716596174136896442918540239045770147167114524082996512814358733879001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (359402537386314196214808485865574579664820036689799055842097465274507828442225558376730091830736601 : Int) * 2870638451285046463070014763101954171398379979855716596174136896442918540239045770147167114524082996512814358733879001 = (359402537386314196214808485865574579664820036689799055842097465274507828442225558376730091830736601 : Int) * 2870638451285046463070014763101954171398379979855716596174136896442918540239045770147167114524082996512814358733879001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P00LogP4 * (q11EdgeS005G026082P00LogY ^ 2)) = q11EdgeS005G026082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P00LogY ^ 2) 4 q11EdgeS005G026082P00LogP4 q11EdgeS005G026082P00LogP5 q11EdgeS005G026082P00LogP4_exact hBridge19
theorem q11EdgeS005G026082P00LogP6_exact : (q11EdgeS005G026082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P00LogP6 := by
  have hBridge1 : q11EdgeS005G026082P00LogP6 = N3.frac (18479804254614354471161898110227093641245368301121262055132891886958539358779552541830349363731855660824314126548159121) (890377542200265136685635522548067750494221911009167949994100079375235183244428418580936906705480499371054742065856362576340764990733229574801) := by simp only [q11EdgeS005G026082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082P00LogP5 = N3.frac (359402537386314196214808485865574579664820036689799055842097465274507828442225558376730091830736601) (2870638451285046463070014763101954171398379979855716596174136896442918540239045770147167114524082996512814358733879001) := by simp only [q11EdgeS005G026082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P00LogY = N3.frac (7170643211) (556926457099) := by simp only [q11EdgeS005G026082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7170643211 : Int) * (7170643211 : Int) * (310167078616844287495801 : Int) = (51418124059460390521 : Int) * 556926457099 * 556926457099 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) = N3.frac (51418124059460390521) (310167078616844287495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P00LogY ^ 2) = (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) := pow_two q11EdgeS005G026082P00LogY
  have hBridge10 : (q11EdgeS005G026082P00LogY ^ 2) = N3.frac (51418124059460390521) (310167078616844287495801) := hBridge9.trans hBridge8
  have hInt11 : (2870638451285046463070014763101954171398379979855716596174136896442918540239045770147167114524082996512814358733879001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (890377542200265136685635522548067750494221911009167949994100079375235183244428418580936906705480499371054742065856362576340764990733229574801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (359402537386314196214808485865574579664820036689799055842097465274507828442225558376730091830736601 : Int) * (51418124059460390521 : Int) * (890377542200265136685635522548067750494221911009167949994100079375235183244428418580936906705480499371054742065856362576340764990733229574801 : Int) = (18479804254614354471161898110227093641245368301121262055132891886958539358779552541830349363731855660824314126548159121 : Int) * 2870638451285046463070014763101954171398379979855716596174136896442918540239045770147167114524082996512814358733879001 * 310167078616844287495801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082P00LogP5 * (q11EdgeS005G026082P00LogY ^ 2)) = N3.frac (18479804254614354471161898110227093641245368301121262055132891886958539358779552541830349363731855660824314126548159121) (890377542200265136685635522548067750494221911009167949994100079375235183244428418580936906705480499371054742065856362576340764990733229574801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (890377542200265136685635522548067750494221911009167949994100079375235183244428418580936906705480499371054742065856362576340764990733229574801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (890377542200265136685635522548067750494221911009167949994100079375235183244428418580936906705480499371054742065856362576340764990733229574801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18479804254614354471161898110227093641245368301121262055132891886958539358779552541830349363731855660824314126548159121 : Int) * 890377542200265136685635522548067750494221911009167949994100079375235183244428418580936906705480499371054742065856362576340764990733229574801 = (18479804254614354471161898110227093641245368301121262055132891886958539358779552541830349363731855660824314126548159121 : Int) * 890377542200265136685635522548067750494221911009167949994100079375235183244428418580936906705480499371054742065856362576340764990733229574801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082P00LogP5 * (q11EdgeS005G026082P00LogY ^ 2)) = q11EdgeS005G026082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P00LogY ^ 2) 5 q11EdgeS005G026082P00LogP5 q11EdgeS005G026082P00LogP6 q11EdgeS005G026082P00LogP5_exact hBridge19
def q11EdgeS005G026082P00LogPositive : QI := ⟨((-733808546439 : Rat) / 1099511627776), ((-733808546437 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082P00LogPositive_exact : logPos q11EdgeS005G026082P00LogArgument q11EdgeS005G026082P00LogK = q11EdgeS005G026082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G026082P00LogArgument q11EdgeS005G026082P00LogK q11EdgeS005G026082P00LogDown q11EdgeS005G026082P00LogUp q11EdgeS005G026082P00LogY q11EdgeS005G026082P00LogH0 q11EdgeS005G026082P00LogP6 q11EdgeS005G026082P00LogPositive
    q11EdgeS005G026082P00LogDown_exact q11EdgeS005G026082P00LogUp_exact q11EdgeS005G026082P00LogY_exact q11EdgeS005G026082P00LogH0_exact q11EdgeS005G026082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P00LogDown = N3.frac (282048550155) (274877906944) := by simp only [q11EdgeS005G026082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P00LogUp = N3.frac (1128194200621) (1099511627776) := by simp only [q11EdgeS005G026082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P00LogY = N3.frac (7170643211) (556926457099) := by simp only [q11EdgeS005G026082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G026082P00LogH0 = N3.frac (9947311931770541990210428804399309366230823965122350937867114063038799054653529881998164813075414406445799497608735577228) (9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465) := by simp only [q11EdgeS005G026082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P00LogP6 = N3.frac (18479804254614354471161898110227093641245368301121262055132891886958539358779552541830349363731855660824314126548159121) (890377542200265136685635522548067750494221911009167949994100079375235183244428418580936906705480499371054742065856362576340764990733229574801) := by simp only [q11EdgeS005G026082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (282048550155 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G026082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (556926457099 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 556926457099 ≤ (7170643211 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G026082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5539615050422172363457913477518130048521261123788130782722954437672939320626176460568033154399512839152392629431331587849702251613035 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7170643211 : Int) * (9947311931770541990210428804399309366230823965122350937867114063038799054653529881998164813075414406445799497608735577228 : Int) * (5539615050422172363457913477518130048521261123788130782722954437672939320626176460568033154399512839152392629431331587849702251613035 : Int) = (71328624771249732131892839767664754640051770524440686536976304276291790470844552005535771631338304344592166806995290501144124399108 : Int) * 556926457099 * 9946762233702685994537601154148271203895386630200058005743384346174712741928293593559934051825947582916901753012890738465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogH0) = N3.frac (71328624771249732131892839767664754640051770524440686536976304276291790470844552005535771631338304344592166806995290501144124399108) (5539615050422172363457913477518130048521261123788130782722954437672939320626176460568033154399512839152392629431331587849702251613035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (5539615050422172363457913477518130048521261123788130782722954437672939320626176460568033154399512839152392629431331587849702251613035 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5539615050422172363457913477518130048521261123788130782722954437672939320626176460568033154399512839152392629431331587849702251613035 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (71328624771249732131892839767664754640051770524440686536976304276291790470844552005535771631338304344592166806995290501144124399108 : Int) * (5539615050422172363457913477518130048521261123788130782722954437672939320626176460568033154399512839152392629431331587849702251613035 : Int) = (142657249542499464263785679535329509280103541048881373073952608552583580941689104011071543262676608689184333613990581002288248798216 : Int) * 1 * 5539615050422172363457913477518130048521261123788130782722954437672939320626176460568033154399512839152392629431331587849702251613035 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogH0)) = N3.frac (142657249542499464263785679535329509280103541048881373073952608552583580941689104011071543262676608689184333613990581002288248798216) (5539615050422172363457913477518130048521261123788130782722954437672939320626176460568033154399512839152392629431331587849702251613035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (890377542200265136685635522548067750494221911009167949994100079375235183244428418580936906705480499371054742065856362576340764990733229574801 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (495874810058109023712777962897916901210965715169033170098074955159284412004213567291592572631535550761154815289520664145068634166016431113344127137962299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7170643211 : Int) * (18479804254614354471161898110227093641245368301121262055132891886958539358779552541830349363731855660824314126548159121 : Int) * (495874810058109023712777962897916901210965715169033170098074955159284412004213567291592572631535550761154815289520664145068634166016431113344127137962299 : Int) = (132512082918959336311784559965973638686857369793629781443390578912016229691508891679693588178802000418721786755263952065546377531 : Int) * 556926457099 * 890377542200265136685635522548067750494221911009167949994100079375235183244428418580936906705480499371054742065856362576340764990733229574801 := by decide +kernel
  have hBridge31 : (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogP6) = N3.frac (132512082918959336311784559965973638686857369793629781443390578912016229691508891679693588178802000418721786755263952065546377531) (495874810058109023712777962897916901210965715169033170098074955159284412004213567291592572631535550761154815289520664145068634166016431113344127137962299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (556926457099 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (7170643211 : Int) * (7170643211 : Int) * (310167078616844287495801 : Int) = (51418124059460390521 : Int) * 556926457099 * 556926457099 := by decide +kernel
  have hBridge36 : (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) = N3.frac (51418124059460390521) (310167078616844287495801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G026082P00LogY ^ 2) = (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogY) := pow_two q11EdgeS005G026082P00LogY
  have hBridge38 : (q11EdgeS005G026082P00LogY ^ 2) = N3.frac (51418124059460390521) (310167078616844287495801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 310167078616844287495801 - (51418124059460390521 : Int) * 1) * (310167078616844287495801 : Int) = (310115660492784827105280 : Int) * 1 * 310167078616844287495801 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G026082P00LogY ^ 2)) = N3.frac (310115660492784827105280) (310167078616844287495801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (495874810058109023712777962897916901210965715169033170098074955159284412004213567291592572631535550761154815289520664145068634166016431113344127137962299 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (310167078616844287495801 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (495792606129132324958039791602500832088771184321228824838823548663432191012569308871571292076912330528672102359712600369759346460936170060478088447262720 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (310115660492784827105280 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (132512082918959336311784559965973638686857369793629781443390578912016229691508891679693588178802000418721786755263952065546377531 : Int) * 310167078616844287495801 * (495792606129132324958039791602500832088771184321228824838823548663432191012569308871571292076912330528672102359712600369759346460936170060478088447262720 : Int) = (132512082918959336311784559965973638686857369793629781443390578912016229691508891679693588178802000418721786755263952065546377531 : Int) * 495874810058109023712777962897916901210965715169033170098074955159284412004213567291592572631535550761154815289520664145068634166016431113344127137962299 * (310115660492784827105280 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogP6) / ((1 : Rat) - (q11EdgeS005G026082P00LogY ^ 2))) = N3.frac (132512082918959336311784559965973638686857369793629781443390578912016229691508891679693588178802000418721786755263952065546377531) (495792606129132324958039791602500832088771184321228824838823548663432191012569308871571292076912330528672102359712600369759346460936170060478088447262720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (495792606129132324958039791602500832088771184321228824838823548663432191012569308871571292076912330528672102359712600369759346460936170060478088447262720 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (247896303064566162479019895801250416044385592160614412419411774331716095506284654435785646038456165264336051179856300184879673230468085030239044223631360 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (132512082918959336311784559965973638686857369793629781443390578912016229691508891679693588178802000418721786755263952065546377531 : Int) * (247896303064566162479019895801250416044385592160614412419411774331716095506284654435785646038456165264336051179856300184879673230468085030239044223631360 : Int) = (132512082918959336311784559965973638686857369793629781443390578912016229691508891679693588178802000418721786755263952065546377531 : Int) * 1 * 495792606129132324958039791602500832088771184321228824838823548663432191012569308871571292076912330528672102359712600369759346460936170060478088447262720 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogP6) / ((1 : Rat) - (q11EdgeS005G026082P00LogY ^ 2)))) = N3.frac (132512082918959336311784559965973638686857369793629781443390578912016229691508891679693588178802000418721786755263952065546377531) (247896303064566162479019895801250416044385592160614412419411774331716095506284654435785646038456165264336051179856300184879673230468085030239044223631360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G026082P00LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G026082P00LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G026082P00LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G026082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1128194200621 : Int) * 274877906944 - (282048550155 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G026082P00LogUp - q11EdgeS005G026082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1128194200620 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (282048550155 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1128194200620 : Int) = (1 : Int) * 1099511627776 * (282048550155 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G026082P00LogUp - q11EdgeS005G026082P00LogDown) / q11EdgeS005G026082P00LogDown) = N3.frac (1) (1128194200620) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5539615050422172363457913477518130048521261123788130782722954437672939320626176460568033154399512839152392629431331587849702251613035 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (247896303064566162479019895801250416044385592160614412419411774331716095506284654435785646038456165264336051179856300184879673230468085030239044223631360 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1272534355731439634058968798446418802361179373091153983752980441569475956932261226103699649664074981690258396056595674282382322583069503155227093681307648 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((142657249542499464263785679535329509280103541048881373073952608552583580941689104011071543262676608689184333613990581002288248798216 : Int) * 247896303064566162479019895801250416044385592160614412419411774331716095506284654435785646038456165264336051179856300184879673230468085030239044223631360 - (132512082918959336311784559965973638686857369793629781443390578912016229691508891679693588178802000418721786755263952065546377531 : Int) * 5539615050422172363457913477518130048521261123788130782722954437672939320626176460568033154399512839152392629431331587849702251613035) * (1272534355731439634058968798446418802361179373091153983752980441569475956932261226103699649664074981690258396056595674282382322583069503155227093681307648 : Int) = (32770553456263887008092425685606835372045142810207839874139739899133227721125397240220000209684202307552232924694657138757881426699094325522164493119919 : Int) * 5539615050422172363457913477518130048521261123788130782722954437672939320626176460568033154399512839152392629431331587849702251613035 * 247896303064566162479019895801250416044385592160614412419411774331716095506284654435785646038456165264336051179856300184879673230468085030239044223631360 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogP6) / ((1 : Rat) - (q11EdgeS005G026082P00LogY ^ 2))))) = N3.frac (32770553456263887008092425685606835372045142810207839874139739899133227721125397240220000209684202307552232924694657138757881426699094325522164493119919) (1272534355731439634058968798446418802361179373091153983752980441569475956932261226103699649664074981690258396056595674282382322583069503155227093681307648) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G026082P00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1272534355731439634058968798446418802361179373091153983752980441569475956932261226103699649664074981690258396056595674282382322583069503155227093681307648 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (606791665902824227361187361930093194180097281022622100712290020737398127046709645320749115783727160306100080517099225178900872508558990075696513024000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((32770553456263887008092425685606835372045142810207839874139739899133227721125397240220000209684202307552232924694657138757881426699094325522164493119919 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 1272534355731439634058968798446418802361179373091153983752980441569475956932261226103699649664074981690258396056595674282382322583069503155227093681307648) * (606791665902824227361187361930093194180097281022622100712290020737398127046709645320749115783727160306100080517099225178900872508558990075696513024000000000000000000000 : Int) = (-404969714824986446497530936369540554851375262786978244765725112114500896519944861843799807471750963900227867677002991250303652300536519172418088771880845155272161313157 : Int) * 1272534355731439634058968798446418802361179373091153983752980441569475956932261226103699649664074981690258396056595674282382322583069503155227093681307648 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogP6) / ((1 : Rat) - (q11EdgeS005G026082P00LogY ^ 2))))) + ((q11EdgeS005G026082P00LogK : Rat) * L2.hi)) = N3.frac (-404969714824986446497530936369540554851375262786978244765725112114500896519944861843799807471750963900227867677002991250303652300536519172418088771880845155272161313157) (606791665902824227361187361930093194180097281022622100712290020737398127046709645320749115783727160306100080517099225178900872508558990075696513024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5539615050422172363457913477518130048521261123788130782722954437672939320626176460568033154399512839152392629431331587849702251613035 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (247896303064566162479019895801250416044385592160614412419411774331716095506284654435785646038456165264336051179856300184879673230468085030239044223631360 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (19088015335971594510884531976696282035417690596367309756294706623542139353983918391555494744961124725353875940848935114235734838746042547328406405219614720 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((142657249542499464263785679535329509280103541048881373073952608552583580941689104011071543262676608689184333613990581002288248798216 : Int) * 247896303064566162479019895801250416044385592160614412419411774331716095506284654435785646038456165264336051179856300184879673230468085030239044223631360 + (132512082918959336311784559965973638686857369793629781443390578912016229691508891679693588178802000418721786755263952065546377531 : Int) * 5539615050422172363457913477518130048521261123788130782722954437672939320626176460568033154399512839152392629431331587849702251613035) * (19088015335971594510884531976696282035417690596367309756294706623542139353983918391555494744961124725353875940848935114235734838746042547328406405219614720 : Int) = (491558301843958305121406792144872050318469156975352358052453874521946634803223240752452453644635526982602166682999392589432704555646725531450561538938559 : Int) * 5539615050422172363457913477518130048521261123788130782722954437672939320626176460568033154399512839152392629431331587849702251613035 * 247896303064566162479019895801250416044385592160614412419411774331716095506284654435785646038456165264336051179856300184879673230468085030239044223631360 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogP6) / ((1 : Rat) - (q11EdgeS005G026082P00LogY ^ 2))))) = N3.frac (491558301843958305121406792144872050318469156975352358052453874521946634803223240752452453644635526982602166682999392589432704555646725531450561538938559) (19088015335971594510884531976696282035417690596367309756294706623542139353983918391555494744961124725353875940848935114235734838746042547328406405219614720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (19088015335971594510884531976696282035417690596367309756294706623542139353983918391555494744961124725353875940848935114235734838746042547328406405219614720 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1128194200620 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1272534355731439634058968798446418802361179373091153983752980441569475956932261226103699649664074981690258396056595674282382322583069503155227093681307648 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((491558301843958305121406792144872050318469156975352358052453874521946634803223240752452453644635526982602166682999392589432704555646725531450561538938559 : Int) * 1128194200620 + (1 : Int) * 19088015335971594510884531976696282035417690596367309756294706623542139353983918391555494744961124725353875940848935114235734838746042547328406405219614720) * (1272534355731439634058968798446418802361179373091153983752980441569475956932261226103699649664074981690258396056595674282382322583069503155227093681307648 : Int) = (32770553457391826112046028930278072159700634159505207144230375840770532803808522763113156697004252245355800796940303669686459592482343344005589368245841 : Int) * 19088015335971594510884531976696282035417690596367309756294706623542139353983918391555494744961124725353875940848935114235734838746042547328406405219614720 * 1128194200620 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogP6) / ((1 : Rat) - (q11EdgeS005G026082P00LogY ^ 2))))) + ((q11EdgeS005G026082P00LogUp - q11EdgeS005G026082P00LogDown) / q11EdgeS005G026082P00LogDown)) = N3.frac (32770553457391826112046028930278072159700634159505207144230375840770532803808522763113156697004252245355800796940303669686459592482343344005589368245841) (1272534355731439634058968798446418802361179373091153983752980441569475956932261226103699649664074981690258396056595674282382322583069503155227093681307648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G026082P00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1272534355731439634058968798446418802361179373091153983752980441569475956932261226103699649664074981690258396056595674282382322583069503155227093681307648 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (606791665902824227361187361930093194180097281022622100712290020737398127046709645320749115783727160306100080517099225178900872508558990075696513024000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((32770553457391826112046028930278072159700634159505207144230375840770532803808522763113156697004252245355800796940303669686459592482343344005589368245841 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 1272534355731439634058968798446418802361179373091153983752980441569475956932261226103699649664074981690258396056595674282382322583069503155227093681307648) * (606791665902824227361187361930093194180097281022622100712290020737398127046709645320749115783727160306100080517099225178900872508558990075696513024000000000000000000000 : Int) = (-404969714824448603219968729338098543770769536474463087985266749861918127571181917639248762795803626194659903351141193196267112954871615201334539654931290948826835893883 : Int) * 1272534355731439634058968798446418802361179373091153983752980441569475956932261226103699649664074981690258396056595674282382322583069503155227093681307648 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogP6) / ((1 : Rat) - (q11EdgeS005G026082P00LogY ^ 2))))) + ((q11EdgeS005G026082P00LogUp - q11EdgeS005G026082P00LogDown) / q11EdgeS005G026082P00LogDown)) + ((q11EdgeS005G026082P00LogK : Rat) * L2.lo)) = N3.frac (-404969714824448603219968729338098543770769536474463087985266749861918127571181917639248762795803626194659903351141193196267112954871615201334539654931290948826835893883) (606791665902824227361187361930093194180097281022622100712290020737398127046709645320749115783727160306100080517099225178900872508558990075696513024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (606791665902824227361187361930093194180097281022622100712290020737398127046709645320749115783727160306100080517099225178900872508558990075696513024000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-733808546439 : Int) * 606791665902824227361187361930093194180097281022622100712290020737398127046709645320749115783727160306100080517099225178900872508558990075696513024000000000000000000000 ≤ (-404969714824986446497530936369540554851375262786978244765725112114500896519944861843799807471750963900227867677002991250303652300536519172418088771880845155272161313157 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-404969714824986446497530936369540554851375262786978244765725112114500896519944861843799807471750963900227867677002991250303652300536519172418088771880845155272161313157 : Int) * 1099511627776 < ((-733808546439 : Int)+1) * 606791665902824227361187361930093194180097281022622100712290020737398127046709645320749115783727160306100080517099225178900872508558990075696513024000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogP6) / ((1 : Rat) - (q11EdgeS005G026082P00LogY ^ 2))))) + ((q11EdgeS005G026082P00LogK : Rat) * L2.hi))) = N3.frac (-733808546439) 1099511627776 := root129_rdn_cert (-733808546439 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (606791665902824227361187361930093194180097281022622100712290020737398127046709645320749115783727160306100080517099225178900872508558990075696513024000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-733808546437 : Int)-1) * 606791665902824227361187361930093194180097281022622100712290020737398127046709645320749115783727160306100080517099225178900872508558990075696513024000000000000000000000 < (-404969714824448603219968729338098543770769536474463087985266749861918127571181917639248762795803626194659903351141193196267112954871615201334539654931290948826835893883 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-404969714824448603219968729338098543770769536474463087985266749861918127571181917639248762795803626194659903351141193196267112954871615201334539654931290948826835893883 : Int) * 1099511627776 ≤ (-733808546437 : Int) * 606791665902824227361187361930093194180097281022622100712290020737398127046709645320749115783727160306100080517099225178900872508558990075696513024000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogP6) / ((1 : Rat) - (q11EdgeS005G026082P00LogY ^ 2))))) + ((q11EdgeS005G026082P00LogUp - q11EdgeS005G026082P00LogDown) / q11EdgeS005G026082P00LogDown)) + ((q11EdgeS005G026082P00LogK : Rat) * L2.lo))) = N3.frac (-733808546437) 1099511627776 := root129_rup_cert (-733808546437 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G026082P00LogPositive.lo = N3.frac (-733808546439) (1099511627776) := by simp only [q11EdgeS005G026082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G026082P00LogPositive.hi = N3.frac (-733808546437) (1099511627776) := by simp only [q11EdgeS005G026082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-733808546439 : Int) * 1099511627776 = (-733808546439 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogP6) / ((1 : Rat) - (q11EdgeS005G026082P00LogY ^ 2))))) + ((q11EdgeS005G026082P00LogK : Rat) * L2.hi))) = q11EdgeS005G026082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-733808546437 : Int) * 1099511627776 = (-733808546437 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082P00LogY * q11EdgeS005G026082P00LogP6) / ((1 : Rat) - (q11EdgeS005G026082P00LogY ^ 2))))) + ((q11EdgeS005G026082P00LogUp - q11EdgeS005G026082P00LogDown) / q11EdgeS005G026082P00LogDown)) + ((q11EdgeS005G026082P00LogK : Rat) * L2.lo))) = q11EdgeS005G026082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G026082P00LogValue : QI := ⟨((-733808546439 : Rat) / 1099511627776), ((-733808546437 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082P00LogValue_exact : logI q11EdgeS005G026082P00LogArgument = q11EdgeS005G026082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G026082P00LogArgument q11EdgeS005G026082P00LogK q11EdgeS005G026082P00LogPositive q11EdgeS005G026082P00LogValue q11EdgeS005G026082P00LogK_exact q11EdgeS005G026082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P00LogArgument = N3.frac (71578542693890702554743216939032986784269921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 139517540416232055270338490418914648025000000 < (71578542693890702554743216939032986784269921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G026082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P00LogPositive.lo = N3.frac (-733808546439) (1099511627776) := by simp only [q11EdgeS005G026082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G026082P00LogPositive.hi = N3.frac (-733808546437) (1099511627776) := by simp only [q11EdgeS005G026082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G026082P00LogValue.lo = N3.frac (-733808546439) (1099511627776) := by simp only [q11EdgeS005G026082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G026082P00LogValue.hi = N3.frac (-733808546437) (1099511627776) := by simp only [q11EdgeS005G026082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-733808546439 : Int) * 1099511627776 = (-733808546439 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082P00LogPositive.lo = q11EdgeS005G026082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-733808546437 : Int) * 1099511627776 = (-733808546437 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G026082P00LogPositive.hi = q11EdgeS005G026082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G026082P00AtanMagnitude : Rat := ((1531314083949501802161 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082P00AtanReduced : Rat := ((1531314083949501802161 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082P00AtanRatio : Rat := ((-2195417907926992791356 : Rat) / 34814011058849501802161)
def q11EdgeS005G026082P00AtanDown : Rat := ((-2166770867 : Rat) / 34359738368)
def q11EdgeS005G026082P00AtanUp : Rat := ((-69336667743 : Rat) / 1099511627776)
def q11EdgeS005G026082P00AtanIndex : Nat := 1
theorem q11EdgeS005G026082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G026082P00AtanArgument = q11EdgeS005G026082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G026082P00AtanArgument = N3.frac (-1531314083949501802161) (8320674243725000000000) := by simp only [q11EdgeS005G026082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1531314083949501802161 : Int) * 1 < (0 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G026082P00AtanArgument) = N3.frac (1531314083949501802161) (8320674243725000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1531314083949501802161) (8320674243725000000000))
  have hBridge8 : q11EdgeS005G026082P00AtanMagnitude = N3.frac (1531314083949501802161) (8320674243725000000000) := by simp only [q11EdgeS005G026082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1531314083949501802161 : Int) * 8320674243725000000000 = (1531314083949501802161 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G026082P00AtanArgument) = q11EdgeS005G026082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G026082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082P00AtanMagnitude = q11EdgeS005G026082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G026082P00AtanMagnitude = N3.frac (1531314083949501802161) (8320674243725000000000) := by simp only [q11EdgeS005G026082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1531314083949501802161 : Int) * 1 ≤ (1 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G026082P00AtanReduced = N3.frac (1531314083949501802161) (8320674243725000000000) := by simp only [q11EdgeS005G026082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1531314083949501802161 : Int) * 8320674243725000000000 = (1531314083949501802161 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082P00AtanMagnitude = q11EdgeS005G026082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G026082P00AtanIndex_exact : atIdx q11EdgeS005G026082P00AtanReduced = q11EdgeS005G026082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G026082P00AtanReduced = N3.frac (1531314083949501802161) (8320674243725000000000) := by simp only [q11EdgeS005G026082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 8320674243725000000000 ≤ (1531314083949501802161 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (1531314083949501802161 : Int) * 8 < (3 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G026082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G026082P00AtanIndex]
theorem q11EdgeS005G026082P00AtanRatio_exact : (q11EdgeS005G026082P00AtanReduced - (q11EdgeS005G026082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082P00AtanReduced * ((q11EdgeS005G026082P00AtanIndex : Rat) / 4)) = q11EdgeS005G026082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G026082P00AtanReduced = N3.frac (1531314083949501802161) (8320674243725000000000) := by simp only [q11EdgeS005G026082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G026082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G026082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G026082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G026082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1531314083949501802161 : Int) * 4 - (1 : Int) * 8320674243725000000000) * (8320674243725000000000 : Int) = (-548854476981748197839 : Int) * 8320674243725000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082P00AtanReduced - ((q11EdgeS005G026082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-548854476981748197839) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33282696974900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1531314083949501802161 : Int) * (1 : Int) * (33282696974900000000000 : Int) = (1531314083949501802161 : Int) * 8320674243725000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082P00AtanReduced * ((q11EdgeS005G026082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1531314083949501802161) (33282696974900000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (33282696974900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33282696974900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 33282696974900000000000 + (1531314083949501802161 : Int) * 1) * (33282696974900000000000 : Int) = (34814011058849501802161 : Int) * 1 * 33282696974900000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G026082P00AtanReduced * ((q11EdgeS005G026082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (34814011058849501802161) (33282696974900000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (33282696974900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34814011058849501802161 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34814011058849501802161 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-548854476981748197839 : Int) * 33282696974900000000000 * (34814011058849501802161 : Int) = (-2195417907926992791356 : Int) * 8320674243725000000000 * (34814011058849501802161 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G026082P00AtanReduced - ((q11EdgeS005G026082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P00AtanReduced * ((q11EdgeS005G026082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2195417907926992791356) (34814011058849501802161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G026082P00AtanRatio = N3.frac (-2195417907926992791356) (34814011058849501802161) := by simp only [q11EdgeS005G026082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (34814011058849501802161 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (34814011058849501802161 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2195417907926992791356 : Int) * 34814011058849501802161 = (-2195417907926992791356 : Int) * 34814011058849501802161 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082P00AtanReduced - ((q11EdgeS005G026082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082P00AtanReduced * ((q11EdgeS005G026082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082P00AtanDown_exact : rdn q11EdgeS005G026082P00AtanRatio = q11EdgeS005G026082P00AtanDown := by
  have hBridge1 : q11EdgeS005G026082P00AtanRatio = N3.frac (-2195417907926992791356) (34814011058849501802161) := by simp only [q11EdgeS005G026082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (34814011058849501802161 : Nat) := by decide +kernel
  have hInt3 : (-69336667744 : Int) * 34814011058849501802161 ≤ (-2195417907926992791356 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2195417907926992791356 : Int) * 1099511627776 < ((-69336667744 : Int)+1) * 34814011058849501802161 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G026082P00AtanRatio) = N3.frac (-69336667744) 1099511627776 := root129_rdn_cert (-69336667744 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P00AtanDown = N3.frac (-2166770867) (34359738368) := by simp only [q11EdgeS005G026082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-69336667744 : Int) * 34359738368 = (-2166770867 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G026082P00AtanRatio) = q11EdgeS005G026082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G026082P00AtanUp_exact : rup q11EdgeS005G026082P00AtanRatio = q11EdgeS005G026082P00AtanUp := by
  have hBridge1 : q11EdgeS005G026082P00AtanRatio = N3.frac (-2195417907926992791356) (34814011058849501802161) := by simp only [q11EdgeS005G026082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (34814011058849501802161 : Nat) := by decide +kernel
  have hInt3 : ((-69336667743 : Int)-1) * 34814011058849501802161 < (-2195417907926992791356 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2195417907926992791356 : Int) * 1099511627776 ≤ (-69336667743 : Int) * 34814011058849501802161 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G026082P00AtanRatio) = N3.frac (-69336667743) 1099511627776 := root129_rup_cert (-69336667743 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082P00AtanUp = N3.frac (-69336667743) (1099511627776) := by simp only [q11EdgeS005G026082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-69336667743 : Int) * 1099511627776 = (-69336667743 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G026082P00AtanRatio) = q11EdgeS005G026082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G026082P00AtanH0 : Rat := ((7936463442747024035250711332434228615228347693137444626078773992641549091151663086801641305250189432410645037 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS005G026082P00AtanH1 : Rat := ((2238443978477748954956393754873147926238496209190435601780103970704292296358789528407707 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS005G026082P00AtanH2 : Rat := ((1137105498023446349565786073930624656070759134581118885362168673757 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS005G026082P00AtanH3 : Rat := ((137560457440270596882530824905024137292153775 : Rat) / (693 * 2 ^ 140))
def q11EdgeS005G026082P00AtanH4 : Rat := ((12944253763980804952463 : Rat) / (99 * 2 ^ 70))
def q11EdgeS005G026082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082P00AtanP1 : Rat := ((4694895990079931689 : Rat) / (1 * 2 ^ 70))
def q11EdgeS005G026082P00AtanP2 : Rat := ((22042048357668622032326443294906392721 : Rat) / (1 * 2 ^ 140))
def q11EdgeS005G026082P00AtanP3 : Rat := ((103485124447566357482643198057564875823112681857086835769 : Rat) / (1 * 2 ^ 210))
def q11EdgeS005G026082P00AtanP4 : Rat := ((485851895801801997787637216054402583671882359120599400231823273712681783841 : Rat) / (1 * 2 ^ 280))
def q11EdgeS005G026082P00AtanP5 : Rat := ((2281024117372612996822456880155318417925246277985899429318606222895258744918521653291944037449 : Rat) / (1 * 2 ^ 350))
def q11EdgeS005G026082P00AtanP6 : Rat := ((10709170981928296204954962747768485629050868053755997317991589247829568786052328688341875963854417426516777821361 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS005G026082P00AtanH6_exact : hsum (-q11EdgeS005G026082P00AtanDown ^ 2) 6 0 = q11EdgeS005G026082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G026082P00AtanDown = N3.frac (-2166770867) (34359738368) := by simp only [q11EdgeS005G026082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2166770867 : Int) * (-2166770867 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4694895990079931689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P00AtanDown ^ 2) = (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) := pow_two q11EdgeS005G026082P00AtanDown
  have hBridge8 : (q11EdgeS005G026082P00AtanDown ^ 2) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P00AtanDown ^ 2)) = N3.frac (-4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G026082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G026082P00AtanH5_exact : hsum (-q11EdgeS005G026082P00AtanDown ^ 2) 5 1 = q11EdgeS005G026082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G026082P00AtanDown = N3.frac (-2166770867) (34359738368) := by simp only [q11EdgeS005G026082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2166770867 : Int) * (-2166770867 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4694895990079931689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P00AtanDown ^ 2) = (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) := pow_two q11EdgeS005G026082P00AtanDown
  have hBridge8 : (q11EdgeS005G026082P00AtanDown ^ 2) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P00AtanDown ^ 2)) = N3.frac (-4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4694895990079931689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH6)) = q11EdgeS005G026082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P00AtanDown ^ 2) 5 0 q11EdgeS005G026082P00AtanH6 q11EdgeS005G026082P00AtanH5 q11EdgeS005G026082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fb97cfd9921e7feb : q11EdgeS005G026082P00AtanH4 = N3.frac (12944253763980804952463) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P00AtanH4_exact : hsum (-q11EdgeS005G026082P00AtanDown ^ 2) 4 2 = q11EdgeS005G026082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G026082P00AtanDown = N3.frac (-2166770867) (34359738368) := by simp only [q11EdgeS005G026082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2166770867 : Int) * (-2166770867 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4694895990079931689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P00AtanDown ^ 2) = (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) := pow_two q11EdgeS005G026082P00AtanDown
  have hBridge8 : (q11EdgeS005G026082P00AtanDown ^ 2) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P00AtanDown ^ 2)) = N3.frac (-4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P00AtanH4 = N3.frac (12944253763980804952463) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_fb97cfd9921e7feb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4694895990079931689 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-4694895990079931689 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH5) = N3.frac (-4694895990079931689) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-4694895990079931689 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12944253763980804952463 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH5)) = N3.frac (12944253763980804952463) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12944253763980804952463 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12944253763980804952463 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH5)) = q11EdgeS005G026082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P00AtanDown ^ 2) 4 1 q11EdgeS005G026082P00AtanH5 q11EdgeS005G026082P00AtanH4 q11EdgeS005G026082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5be984b149293a34 : q11EdgeS005G026082P00AtanH3 = N3.frac (137560457440270596882530824905024137292153775) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P00AtanH3_exact : hsum (-q11EdgeS005G026082P00AtanDown ^ 2) 3 3 = q11EdgeS005G026082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G026082P00AtanDown = N3.frac (-2166770867) (34359738368) := by simp only [q11EdgeS005G026082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2166770867 : Int) * (-2166770867 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4694895990079931689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P00AtanDown ^ 2) = (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) := pow_two q11EdgeS005G026082P00AtanDown
  have hBridge8 : (q11EdgeS005G026082P00AtanDown ^ 2) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P00AtanDown ^ 2)) = N3.frac (-4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P00AtanH3 = N3.frac (137560457440270596882530824905024137292153775) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_5be984b149293a34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P00AtanH4 = N3.frac (12944253763980804952463) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_fb97cfd9921e7feb
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4694895990079931689 : Int) * (12944253763980804952463 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-60771925091090543674490272426799932300007 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH4) = N3.frac (-60771925091090543674490272426799932300007) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-60771925091090543674490272426799932300007 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137560457440270596882530824905024137292153775 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH4)) = N3.frac (137560457440270596882530824905024137292153775) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137560457440270596882530824905024137292153775 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137560457440270596882530824905024137292153775 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH4)) = q11EdgeS005G026082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P00AtanDown ^ 2) 3 2 q11EdgeS005G026082P00AtanH4 q11EdgeS005G026082P00AtanH3 q11EdgeS005G026082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d2a53d046f309235 : q11EdgeS005G026082P00AtanH2 = N3.frac (1137105498023446349565786073930624656070759134581118885362168673757) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P00AtanH2_exact : hsum (-q11EdgeS005G026082P00AtanDown ^ 2) 2 4 = q11EdgeS005G026082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G026082P00AtanDown = N3.frac (-2166770867) (34359738368) := by simp only [q11EdgeS005G026082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2166770867 : Int) * (-2166770867 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4694895990079931689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P00AtanDown ^ 2) = (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) := pow_two q11EdgeS005G026082P00AtanDown
  have hBridge8 : (q11EdgeS005G026082P00AtanDown ^ 2) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P00AtanDown ^ 2)) = N3.frac (-4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P00AtanH2 = N3.frac (1137105498023446349565786073930624656070759134581118885362168673757) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d2a53d046f309235
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P00AtanH3 = N3.frac (137560457440270596882530824905024137292153775) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_5be984b149293a34
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4694895990079931689 : Int) * (137560457440270596882530824905024137292153775 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-645832040029887529521513916323848776455364060590391987683475975 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH3) = N3.frac (-645832040029887529521513916323848776455364060590391987683475975) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-645832040029887529521513916323848776455364060590391987683475975 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1137105498023446349565786073930624656070759134581118885362168673757 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH3)) = N3.frac (1137105498023446349565786073930624656070759134581118885362168673757) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1137105498023446349565786073930624656070759134581118885362168673757 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1137105498023446349565786073930624656070759134581118885362168673757 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH3)) = q11EdgeS005G026082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P00AtanDown ^ 2) 2 3 q11EdgeS005G026082P00AtanH3 q11EdgeS005G026082P00AtanH2 q11EdgeS005G026082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a97580d2aad23058 : q11EdgeS005G026082P00AtanH1 = N3.frac (2238443978477748954956393754873147926238496209190435601780103970704292296358789528407707) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P00AtanH1_exact : hsum (-q11EdgeS005G026082P00AtanDown ^ 2) 1 5 = q11EdgeS005G026082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G026082P00AtanDown = N3.frac (-2166770867) (34359738368) := by simp only [q11EdgeS005G026082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2166770867 : Int) * (-2166770867 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4694895990079931689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P00AtanDown ^ 2) = (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) := pow_two q11EdgeS005G026082P00AtanDown
  have hBridge8 : (q11EdgeS005G026082P00AtanDown ^ 2) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P00AtanDown ^ 2)) = N3.frac (-4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P00AtanH1 = N3.frac (2238443978477748954956393754873147926238496209190435601780103970704292296358789528407707) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a97580d2aad23058
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P00AtanH2 = N3.frac (1137105498023446349565786073930624656070759134581118885362168673757) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d2a53d046f309235
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4694895990079931689 : Int) * (1137105498023446349565786073930624656070759134581118885362168673757 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-5338592042968121955584747508016410933483689914785545265739362544142153053226286985573 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH2) = N3.frac (-5338592042968121955584747508016410933483689914785545265739362544142153053226286985573) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-5338592042968121955584747508016410933483689914785545265739362544142153053226286985573 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2238443978477748954956393754873147926238496209190435601780103970704292296358789528407707 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH2)) = N3.frac (2238443978477748954956393754873147926238496209190435601780103970704292296358789528407707) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2238443978477748954956393754873147926238496209190435601780103970704292296358789528407707 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2238443978477748954956393754873147926238496209190435601780103970704292296358789528407707 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH2)) = q11EdgeS005G026082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P00AtanDown ^ 2) 1 4 q11EdgeS005G026082P00AtanH2 q11EdgeS005G026082P00AtanH1 q11EdgeS005G026082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f877b5b71a750294 : q11EdgeS005G026082P00AtanH0 = N3.frac (7936463442747024035250711332434228615228347693137444626078773992641549091151663086801641305250189432410645037) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P00AtanH0_exact : hsum (-q11EdgeS005G026082P00AtanDown ^ 2) 0 6 = q11EdgeS005G026082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G026082P00AtanDown = N3.frac (-2166770867) (34359738368) := by simp only [q11EdgeS005G026082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2166770867 : Int) * (-2166770867 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4694895990079931689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082P00AtanDown ^ 2) = (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) := pow_two q11EdgeS005G026082P00AtanDown
  have hBridge8 : (q11EdgeS005G026082P00AtanDown ^ 2) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082P00AtanDown ^ 2)) = N3.frac (-4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082P00AtanH0 = N3.frac (7936463442747024035250711332434228615228347693137444626078773992641549091151663086801641305250189432410645037) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_f877b5b71a750294
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082P00AtanH1 = N3.frac (2238443978477748954956393754873147926238496209190435601780103970704292296358789528407707) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a97580d2aad23058
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4694895990079931689 : Int) * (2238443978477748954956393754873147926238496209190435601780103970704292296358789528407707 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-10509261658573752480783069787502634631749994330649467671971335834138674494936773160972981276396071501127123 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH1) = N3.frac (-10509261658573752480783069787502634631749994330649467671971335834138674494936773160972981276396071501127123) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-10509261658573752480783069787502634631749994330649467671971335834138674494936773160972981276396071501127123 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7936463442747024035250711332434228615228347693137444626078773992641549091151663086801641305250189432410645037 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH1)) = N3.frac (7936463442747024035250711332434228615228347693137444626078773992641549091151663086801641305250189432410645037) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7936463442747024035250711332434228615228347693137444626078773992641549091151663086801641305250189432410645037 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7936463442747024035250711332434228615228347693137444626078773992641549091151663086801641305250189432410645037 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082P00AtanDown ^ 2)) * q11EdgeS005G026082P00AtanH1)) = q11EdgeS005G026082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082P00AtanDown ^ 2) 0 5 q11EdgeS005G026082P00AtanH1 q11EdgeS005G026082P00AtanH0 q11EdgeS005G026082P00AtanH1_exact hBridge33
theorem q11EdgeS005G026082P00AtanP0_exact : (q11EdgeS005G026082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G026082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_51d49214b289460e : q11EdgeS005G026082P00AtanP1 = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P00AtanP1_exact : (q11EdgeS005G026082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G026082P00AtanP1 = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_51d49214b289460e
  have hBridge2 : q11EdgeS005G026082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082P00AtanDown = N3.frac (-2166770867) (34359738368) := by simp only [q11EdgeS005G026082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2166770867 : Int) * (-2166770867 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4694895990079931689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P00AtanDown ^ 2) = (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) := pow_two q11EdgeS005G026082P00AtanDown
  have hBridge10 : (q11EdgeS005G026082P00AtanDown ^ 2) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4694895990079931689 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4694895990079931689 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P00AtanP0 * (q11EdgeS005G026082P00AtanDown ^ 2)) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4694895990079931689 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (4694895990079931689 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P00AtanP0 * (q11EdgeS005G026082P00AtanDown ^ 2)) = q11EdgeS005G026082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P00AtanDown ^ 2) 0 q11EdgeS005G026082P00AtanP0 q11EdgeS005G026082P00AtanP1 q11EdgeS005G026082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b79259a52b1528c0 : q11EdgeS005G026082P00AtanP2 = N3.frac (22042048357668622032326443294906392721) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P00AtanP2_exact : (q11EdgeS005G026082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G026082P00AtanP2 = N3.frac (22042048357668622032326443294906392721) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_b79259a52b1528c0
  have hBridge2 : q11EdgeS005G026082P00AtanP1 = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_51d49214b289460e
  have hBridge3 : q11EdgeS005G026082P00AtanDown = N3.frac (-2166770867) (34359738368) := by simp only [q11EdgeS005G026082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2166770867 : Int) * (-2166770867 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4694895990079931689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P00AtanDown ^ 2) = (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) := pow_two q11EdgeS005G026082P00AtanDown
  have hBridge10 : (q11EdgeS005G026082P00AtanDown ^ 2) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4694895990079931689 : Int) * (4694895990079931689 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (22042048357668622032326443294906392721 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P00AtanP1 * (q11EdgeS005G026082P00AtanDown ^ 2)) = N3.frac (22042048357668622032326443294906392721) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22042048357668622032326443294906392721 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (22042048357668622032326443294906392721 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P00AtanP1 * (q11EdgeS005G026082P00AtanDown ^ 2)) = q11EdgeS005G026082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P00AtanDown ^ 2) 1 q11EdgeS005G026082P00AtanP1 q11EdgeS005G026082P00AtanP2 q11EdgeS005G026082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_99c1df7bb239b471 : q11EdgeS005G026082P00AtanP3 = N3.frac (103485124447566357482643198057564875823112681857086835769) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P00AtanP3_exact : (q11EdgeS005G026082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G026082P00AtanP3 = N3.frac (103485124447566357482643198057564875823112681857086835769) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_99c1df7bb239b471
  have hBridge2 : q11EdgeS005G026082P00AtanP2 = N3.frac (22042048357668622032326443294906392721) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_b79259a52b1528c0
  have hBridge3 : q11EdgeS005G026082P00AtanDown = N3.frac (-2166770867) (34359738368) := by simp only [q11EdgeS005G026082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2166770867 : Int) * (-2166770867 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4694895990079931689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P00AtanDown ^ 2) = (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) := pow_two q11EdgeS005G026082P00AtanDown
  have hBridge10 : (q11EdgeS005G026082P00AtanDown ^ 2) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22042048357668622032326443294906392721 : Int) * (4694895990079931689 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (103485124447566357482643198057564875823112681857086835769 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P00AtanP2 * (q11EdgeS005G026082P00AtanDown ^ 2)) = N3.frac (103485124447566357482643198057564875823112681857086835769) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103485124447566357482643198057564875823112681857086835769 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (103485124447566357482643198057564875823112681857086835769 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P00AtanP2 * (q11EdgeS005G026082P00AtanDown ^ 2)) = q11EdgeS005G026082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P00AtanDown ^ 2) 2 q11EdgeS005G026082P00AtanP2 q11EdgeS005G026082P00AtanP3 q11EdgeS005G026082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b21ab135f21e8ae1 : q11EdgeS005G026082P00AtanP4 = N3.frac (485851895801801997787637216054402583671882359120599400231823273712681783841) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P00AtanP4_exact : (q11EdgeS005G026082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G026082P00AtanP4 = N3.frac (485851895801801997787637216054402583671882359120599400231823273712681783841) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_b21ab135f21e8ae1
  have hBridge2 : q11EdgeS005G026082P00AtanP3 = N3.frac (103485124447566357482643198057564875823112681857086835769) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_99c1df7bb239b471
  have hBridge3 : q11EdgeS005G026082P00AtanDown = N3.frac (-2166770867) (34359738368) := by simp only [q11EdgeS005G026082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2166770867 : Int) * (-2166770867 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4694895990079931689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P00AtanDown ^ 2) = (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) := pow_two q11EdgeS005G026082P00AtanDown
  have hBridge10 : (q11EdgeS005G026082P00AtanDown ^ 2) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103485124447566357482643198057564875823112681857086835769 : Int) * (4694895990079931689 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (485851895801801997787637216054402583671882359120599400231823273712681783841 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P00AtanP3 * (q11EdgeS005G026082P00AtanDown ^ 2)) = N3.frac (485851895801801997787637216054402583671882359120599400231823273712681783841) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (485851895801801997787637216054402583671882359120599400231823273712681783841 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (485851895801801997787637216054402583671882359120599400231823273712681783841 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P00AtanP3 * (q11EdgeS005G026082P00AtanDown ^ 2)) = q11EdgeS005G026082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P00AtanDown ^ 2) 3 q11EdgeS005G026082P00AtanP3 q11EdgeS005G026082P00AtanP4 q11EdgeS005G026082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f618682503fe3b9e : q11EdgeS005G026082P00AtanP5 = N3.frac (2281024117372612996822456880155318417925246277985899429318606222895258744918521653291944037449) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P00AtanP5_exact : (q11EdgeS005G026082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G026082P00AtanP5 = N3.frac (2281024117372612996822456880155318417925246277985899429318606222895258744918521653291944037449) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_f618682503fe3b9e
  have hBridge2 : q11EdgeS005G026082P00AtanP4 = N3.frac (485851895801801997787637216054402583671882359120599400231823273712681783841) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_b21ab135f21e8ae1
  have hBridge3 : q11EdgeS005G026082P00AtanDown = N3.frac (-2166770867) (34359738368) := by simp only [q11EdgeS005G026082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2166770867 : Int) * (-2166770867 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4694895990079931689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P00AtanDown ^ 2) = (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) := pow_two q11EdgeS005G026082P00AtanDown
  have hBridge10 : (q11EdgeS005G026082P00AtanDown ^ 2) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (485851895801801997787637216054402583671882359120599400231823273712681783841 : Int) * (4694895990079931689 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (2281024117372612996822456880155318417925246277985899429318606222895258744918521653291944037449 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P00AtanP4 * (q11EdgeS005G026082P00AtanDown ^ 2)) = N3.frac (2281024117372612996822456880155318417925246277985899429318606222895258744918521653291944037449) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2281024117372612996822456880155318417925246277985899429318606222895258744918521653291944037449 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (2281024117372612996822456880155318417925246277985899429318606222895258744918521653291944037449 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P00AtanP4 * (q11EdgeS005G026082P00AtanDown ^ 2)) = q11EdgeS005G026082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P00AtanDown ^ 2) 4 q11EdgeS005G026082P00AtanP4 q11EdgeS005G026082P00AtanP5 q11EdgeS005G026082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_13fa3fc2a7d7b3fa : q11EdgeS005G026082P00AtanP6 = N3.frac (10709170981928296204954962747768485629050868053755997317991589247829568786052328688341875963854417426516777821361) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P00AtanP6_exact : (q11EdgeS005G026082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G026082P00AtanP6 = N3.frac (10709170981928296204954962747768485629050868053755997317991589247829568786052328688341875963854417426516777821361) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_13fa3fc2a7d7b3fa
  have hBridge2 : q11EdgeS005G026082P00AtanP5 = N3.frac (2281024117372612996822456880155318417925246277985899429318606222895258744918521653291944037449) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_f618682503fe3b9e
  have hBridge3 : q11EdgeS005G026082P00AtanDown = N3.frac (-2166770867) (34359738368) := by simp only [q11EdgeS005G026082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2166770867 : Int) * (-2166770867 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (4694895990079931689 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082P00AtanDown ^ 2) = (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanDown) := pow_two q11EdgeS005G026082P00AtanDown
  have hBridge10 : (q11EdgeS005G026082P00AtanDown ^ 2) = N3.frac (4694895990079931689) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2281024117372612996822456880155318417925246277985899429318606222895258744918521653291944037449 : Int) * (4694895990079931689 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (10709170981928296204954962747768485629050868053755997317991589247829568786052328688341875963854417426516777821361 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082P00AtanP5 * (q11EdgeS005G026082P00AtanDown ^ 2)) = N3.frac (10709170981928296204954962747768485629050868053755997317991589247829568786052328688341875963854417426516777821361) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10709170981928296204954962747768485629050868053755997317991589247829568786052328688341875963854417426516777821361 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (10709170981928296204954962747768485629050868053755997317991589247829568786052328688341875963854417426516777821361 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082P00AtanP5 * (q11EdgeS005G026082P00AtanDown ^ 2)) = q11EdgeS005G026082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082P00AtanDown ^ 2) 5 q11EdgeS005G026082P00AtanP5 q11EdgeS005G026082P00AtanP6 q11EdgeS005G026082P00AtanP5_exact hBridge19
def q11EdgeS005G026082P00AtanSeries : QI := ⟨((-263926535321294325496314229605678192346396075177326094657041868639061032461748157877375709260265861912403022204933032462765301889643938765403 : Rat) / (45045 * 2 ^ 455)), ((-263926535317482674627766690831156397227447945707009294444556698175527913804534804675557331095120564876447463375603991352804335856624118080933 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS005G026082P00AtanShifted : QI := ⟨((72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957 : Rat) / (4295825958251953125 * 2 ^ 455)), ((72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS005G026082P00AtanPositive : QI := ⟨((72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957 : Rat) / (4295825958251953125 * 2 ^ 455)), ((72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS005G026082P00AtanValue : QI := ⟨((-100055956673 : Rat) / 549755813888), ((-1563374323 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_d3c9003eeaa9062f : q11EdgeS005G026082P00AtanSeries.lo = N3.frac (-263926535321294325496314229605678192346396075177326094657041868639061032461748157877375709260265861912403022204933032462765301889643938765403) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_31628780b206528e : q11EdgeS005G026082P00AtanSeries.hi = N3.frac (-263926535317482674627766690831156397227447945707009294444556698175527913804534804675557331095120564876447463375603991352804335856624118080933) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P00AtanSeries_exact : atser q11EdgeS005G026082P00AtanRatio = q11EdgeS005G026082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G026082P00AtanRatio q11EdgeS005G026082P00AtanDown q11EdgeS005G026082P00AtanUp q11EdgeS005G026082P00AtanH0 q11EdgeS005G026082P00AtanP6 q11EdgeS005G026082P00AtanSeries
    q11EdgeS005G026082P00AtanDown_exact q11EdgeS005G026082P00AtanUp_exact q11EdgeS005G026082P00AtanH0_exact q11EdgeS005G026082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P00AtanDown = N3.frac (-2166770867) (34359738368) := by simp only [q11EdgeS005G026082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082P00AtanUp = N3.frac (-69336667743) (1099511627776) := by simp only [q11EdgeS005G026082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082P00AtanH0 = N3.frac (7936463442747024035250711332434228615228347693137444626078773992641549091151663086801641305250189432410645037) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_f877b5b71a750294
  have hBridge7 : q11EdgeS005G026082P00AtanP6 = N3.frac (10709170981928296204954962747768485629050868053755997317991589247829568786052328688341875963854417426516777821361) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_13fa3fc2a7d7b3fa
  have hInt8 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-2166770867 : Int) * 1 < (0 : Int) * 34359738368 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-2166770867 : Int) * (7936463442747024035250711332434228615228347693137444626078773992641549091151663086801641305250189432410645037 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (-17196497774754774130530022356145238757094536334036870842613195934332980944457751055081088587999964608378651246849737079 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanH0) = N3.frac (-17196497774754774130530022356145238757094536334036870842613195934332980944457751055081088587999964608378651246849737079) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G026082P00AtanDown) = N3.frac (2166770867) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2166770867) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2166770867 : Int) * (10709170981928296204954962747768485629050868053755997317991589247829568786052328688341875963854417426516777821361 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (23204319693364015699843074328935023921735589759939484915154310533227552626790741739407499374607296709033667470036745089987 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G026082P00AtanDown) * q11EdgeS005G026082P00AtanP6) = N3.frac (23204319693364015699843074328935023921735589759939484915154310533227552626790741739407499374607296709033667470036745089987) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (23204319693364015699843074328935023921735589759939484915154310533227552626790741739407499374607296709033667470036745089987 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (23204319693364015699843074328935023921735589759939484915154310533227552626790741739407499374607296709033667470036745089987 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G026082P00AtanDown) * q11EdgeS005G026082P00AtanP6) / (13 : Rat)) = N3.frac (23204319693364015699843074328935023921735589759939484915154310533227552626790741739407499374607296709033667470036745089987) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-17196497774754774130530022356145238757094536334036870842613195934332980944457751055081088587999964608378651246849737079 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (23204319693364015699843074328935023921735589759939484915154310533227552626790741739407499374607296709033667470036745089987 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-263926535321294325496314229605678192346396075177326094657041868639061032461748157877375709260265861912403022204933032462765301889643938765403 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanH0) - (((-q11EdgeS005G026082P00AtanDown) * q11EdgeS005G026082P00AtanP6) / (13 : Rat))) = N3.frac (-263926535321294325496314229605678192346396075177326094657041868639061032461748157877375709260265861912403022204933032462765301889643938765403) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-17196497774754774130530022356145238757094536334036870842613195934332980944457751055081088587999964608378651246849737079 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (23204319693364015699843074328935023921735589759939484915154310533227552626790741739407499374607296709033667470036745089987 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-263926535321294164690378754593049392433890975657610317029404832258430570442376162610436005600425607818432356176366838859449734535000465155493 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanH0) + (((-q11EdgeS005G026082P00AtanDown) * q11EdgeS005G026082P00AtanP6) / (13 : Rat))) = N3.frac (-263926535321294164690378754593049392433890975657610317029404832258430570442376162610436005600425607818432356176366838859449734535000465155493) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-69336667743 : Int) * 34359738368 - (-2166770867 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge44 : (q11EdgeS005G026082P00AtanUp - q11EdgeS005G026082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-263926535321294164690378754593049392433890975657610317029404832258430570442376162610436005600425607818432356176366838859449734535000465155493 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-263926535317482674627766690831156397227447945707009294444556698175527913804534804675557331095120564876447463375603991352804335856624118080933 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanH0) + (((-q11EdgeS005G026082P00AtanDown) * q11EdgeS005G026082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P00AtanUp - q11EdgeS005G026082P00AtanDown)) = N3.frac (-263926535317482674627766690831156397227447945707009294444556698175527913804534804675557331095120564876447463375603991352804335856624118080933) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G026082P00AtanSeries.lo = N3.frac (-263926535321294325496314229605678192346396075177326094657041868639061032461748157877375709260265861912403022204933032462765301889643938765403) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d3c9003eeaa9062f
  have hBridge53 : q11EdgeS005G026082P00AtanSeries.hi = N3.frac (-263926535317482674627766690831156397227447945707009294444556698175527913804534804675557331095120564876447463375603991352804335856624118080933) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_31628780b206528e
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-263926535321294325496314229605678192346396075177326094657041868639061032461748157877375709260265861912403022204933032462765301889643938765403 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (-263926535321294325496314229605678192346396075177326094657041868639061032461748157877375709260265861912403022204933032462765301889643938765403 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanH0) - (((-q11EdgeS005G026082P00AtanDown) * q11EdgeS005G026082P00AtanP6) / (13 : Rat))) = q11EdgeS005G026082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-263926535317482674627766690831156397227447945707009294444556698175527913804534804675557331095120564876447463375603991352804335856624118080933 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (-263926535317482674627766690831156397227447945707009294444556698175527913804534804675557331095120564876447463375603991352804335856624118080933 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G026082P00AtanDown * q11EdgeS005G026082P00AtanH0) + (((-q11EdgeS005G026082P00AtanDown) * q11EdgeS005G026082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G026082P00AtanUp - q11EdgeS005G026082P00AtanDown)) = q11EdgeS005G026082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_51b7d6e60ef621a2 : q11EdgeS005G026082P00AtanShifted.lo = N3.frac (72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a232ddd0a77a2b78 : q11EdgeS005G026082P00AtanShifted.hi = N3.frac (72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P00AtanShifted_exact : atanS q11EdgeS005G026082P00AtanReduced = q11EdgeS005G026082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G026082P00AtanReduced q11EdgeS005G026082P00AtanRatio q11EdgeS005G026082P00AtanIndex q11EdgeS005G026082P00AtanSeries q11EdgeS005G026082P00AtanShifted
    q11EdgeS005G026082P00AtanIndex_exact q11EdgeS005G026082P00AtanRatio_exact q11EdgeS005G026082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082P00AtanSeries.lo = N3.frac (-263926535321294325496314229605678192346396075177326094657041868639061032461748157877375709260265861912403022204933032462765301889643938765403) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_d3c9003eeaa9062f
  have hBridge9 : q11EdgeS005G026082P00AtanSeries.hi = N3.frac (-263926535317482674627766690831156397227447945707009294444556698175527913804534804675557331095120564876447463375603991352804335856624118080933) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_31628780b206528e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (-263926535321294325496314229605678192346396075177326094657041868639061032461748157877375709260265861912403022204933032462765301889643938765403 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G026082P00AtanSeries.lo) = N3.frac (72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (-263926535317482674627766690831156397227447945707009294444556698175527913804534804675557331095120564876447463375603991352804335856624118080933 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G026082P00AtanSeries.hi) = N3.frac (72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G026082P00AtanShifted.lo = N3.frac (72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_51b7d6e60ef621a2
  have hBridge21 : q11EdgeS005G026082P00AtanShifted.hi = N3.frac (72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a232ddd0a77a2b78
  have hInt22 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G026082P00AtanSeries.lo) = q11EdgeS005G026082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G026082P00AtanSeries.hi) = q11EdgeS005G026082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G026082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5118fbf7d5dcb350 : q11EdgeS005G026082P00AtanPositive.lo = N3.frac (72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4bccad66cbc1af37 : q11EdgeS005G026082P00AtanPositive.hi = N3.frac (72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G026082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082P00AtanPositive_exact : atanP q11EdgeS005G026082P00AtanMagnitude = q11EdgeS005G026082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082P00AtanMagnitude q11EdgeS005G026082P00AtanReduced q11EdgeS005G026082P00AtanShifted q11EdgeS005G026082P00AtanPositive
    q11EdgeS005G026082P00AtanReduced_exact q11EdgeS005G026082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P00AtanMagnitude = N3.frac (1531314083949501802161) (8320674243725000000000) := by simp only [q11EdgeS005G026082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1531314083949501802161 : Int) * 1 ≤ (1 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P00AtanShifted.lo = N3.frac (72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_51b7d6e60ef621a2
  have hBridge10 : q11EdgeS005G026082P00AtanShifted.hi = N3.frac (72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a232ddd0a77a2b78
  have hBridge11 : q11EdgeS005G026082P00AtanPositive.lo = N3.frac (72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5118fbf7d5dcb350
  have hBridge12 : q11EdgeS005G026082P00AtanPositive.hi = N3.frac (72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_4bccad66cbc1af37
  have hInt13 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G026082P00AtanShifted.lo = q11EdgeS005G026082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G026082P00AtanShifted.hi = q11EdgeS005G026082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G026082P00AtanValue_exact : atanI q11EdgeS005G026082P00AtanArgument = q11EdgeS005G026082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G026082P00AtanArgument q11EdgeS005G026082P00AtanMagnitude q11EdgeS005G026082P00AtanPositive q11EdgeS005G026082P00AtanValue
    q11EdgeS005G026082P00AtanMagnitude_exact q11EdgeS005G026082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P00AtanArgument = N3.frac (-1531314083949501802161) (8320674243725000000000) := by simp only [q11EdgeS005G026082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1531314083949501802161 : Int) * 1 < (0 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082P00AtanPositive.lo = N3.frac (72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5118fbf7d5dcb350
  have hBridge10 : q11EdgeS005G026082P00AtanPositive.hi = N3.frac (72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_4bccad66cbc1af37
  have hBridge11 : (-q11EdgeS005G026082P00AtanPositive.hi) = N3.frac (-72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-200111913346 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) ≤ (-72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 342968632782627372938272914334827557347352571855506137086206638341112536165942600823069243161059684363227385448930987398338259279755610428973606973269344256 rfl
  have hInt14 : (-72739083206681691567419075988745090803126986097938693125927980306677210463423911136113223562408792075785431997536812475723276365623654399099515435928903019 : Int) * 1099511627776 < ((-200111913346 : Int)+1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 56695067606723364180798019824293100000789213937465567325166970327001437626391498984404827632415410982042973263889569059377391725627045571026393026730655743 rfl
  have hBridge15 : (rdn (-q11EdgeS005G026082P00AtanPositive.hi)) = N3.frac (-200111913346) 1099511627776 := root129_rdn_cert (-200111913346 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G026082P00AtanPositive.lo) = N3.frac (-72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-200111913344 : Int)-1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) < (-72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 342985495385956809178647751931472575846109047538504463923951031898930499858129708649736810584493122098303611833543448546875265980288514331933237045905850367 rfl
  have hInt19 : (-72739083206318184212975612276004090447458396701704802376905031766263722016643652665246647965712824644073281666568354305643452846281907950522196011359543957 : Int) * 1099511627776 ≤ (-200111913344 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 56678205003393927940423182227648081502032738254467240487422576769183473934204391157737260208981973246966746879277107910840385025094141668066762954094149632 rfl
  have hBridge20 : (rup (-q11EdgeS005G026082P00AtanPositive.lo)) = N3.frac (-200111913344) 1099511627776 := root129_rup_cert (-200111913344 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G026082P00AtanValue.lo = N3.frac (-100055956673) (549755813888) := by simp only [q11EdgeS005G026082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G026082P00AtanValue.hi = N3.frac (-1563374323) (8589934592) := by simp only [q11EdgeS005G026082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-200111913346 : Int) * 549755813888 = (-100055956673 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G026082P00AtanPositive.hi)) = q11EdgeS005G026082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-200111913344 : Int) * 8589934592 = (-1563374323 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G026082P00AtanPositive.lo)) = q11EdgeS005G026082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G026082P00 : EV := ⟨⟨((12286008973 : Rat) / 274877906944), ((49144035895 : Rat) / 1099511627776)⟩, ⟨((-733808546439 : Rat) / 2199023255552), ((-733808546437 : Rat) / 2199023255552)⟩, ⟨((-100055956673 : Rat) / 549755813888), ((-1563374323 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS005G026082P00AtU_exact : edge q11EdgeS005G026082P00U q11EdgeS005G026082Y = q11EdgeS005G026082P00 := by
  refine q11Edge082_exact q11EdgeS005G026082P00U q11EdgeS005G026082Y q11EdgeS005G026082P00LogArgument q11EdgeS005G026082P00AtanArgument q11EdgeS005G026082P00LogValue q11EdgeS005G026082P00AtanValue q11EdgeS005G026082P00
    q11EdgeS005G026082P00LogArgument_exact q11EdgeS005G026082P00AtanArgument_exact q11EdgeS005G026082P00LogValue_exact q11EdgeS005G026082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082P00U = N3.frac (-1531314083949501802161) (11811754332707400805000) := by simp only [q11EdgeS005G026082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-1531314083949501802161 : Int) * 1 < (0 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge19 : q11EdgeS005G026082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2362350866541480161 ≤ (1664134848745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G026082P00LogValue.lo = N3.frac (-733808546439) (1099511627776) := by simp only [q11EdgeS005G026082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G026082P00LogValue.hi = N3.frac (-733808546437) (1099511627776) := by simp only [q11EdgeS005G026082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-733808546439 : Int) * (2199023255552 : Int) = (-733808546439 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P00LogValue.lo) = N3.frac (-733808546439) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-733808546437 : Int) * (2199023255552 : Int) = (-733808546437 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P00LogValue.hi) = N3.frac (-733808546437) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G026082P00AtanValue.lo = N3.frac (-100055956673) (549755813888) := by simp only [q11EdgeS005G026082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G026082P00AtanValue.hi = N3.frac (-1563374323) (8589934592) := by simp only [q11EdgeS005G026082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-733808546437 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2932831801989 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P00LogValue.hi) - (1 : Rat)) = N3.frac (-2932831801989) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1531314083949501802161 : Int) * (-2932831801989 : Int) * (25974322466490669872455205519360000 : Int) = (4491086644240752192510648604298229 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P00LogValue.hi) - (1 : Rat))) = N3.frac (4491086644240752192510648604298229) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (20292439426945835837855629312 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1664134848745000000 : Int) * (-100055956673 : Int) * (20292439426945835837855629312 : Int) = (-2601665692563423881646640625 : Int) * 2362350866541480161 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G026082Y * q11EdgeS005G026082P00AtanValue.lo) = N3.frac (-2601665692563423881646640625) (20292439426945835837855629312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (20292439426945835837855629312 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((4491086644240752192510648604298229 : Int) * 20292439426945835837855629312 + (-2601665692563423881646640625 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (1160954557759569624002948604298229 : Int) * 25974322466490669872455205519360000 * 20292439426945835837855629312 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P00AtanValue.lo)) = N3.frac (1160954557759569624002948604298229) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-733808546439 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2932831801991 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P00LogValue.lo) - (1 : Rat)) = N3.frac (-2932831801991) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1531314083949501802161 : Int) * (-2932831801991 : Int) * (25974322466490669872455205519360000 : Int) = (4491086644243814820678547607902551 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P00LogValue.lo) - (1 : Rat))) = N3.frac (4491086644243814820678547607902551) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (317069366046028684966494208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1664134848745000000 : Int) * (-1563374323 : Int) * (317069366046028684966494208 : Int) = (-40651026445897215228671875 : Int) * 2362350866541480161 * 8589934592 := by decide +kernel
  have hBridge72 : (q11EdgeS005G026082Y * q11EdgeS005G026082P00AtanValue.hi) = N3.frac (-40651026445897215228671875) (317069366046028684966494208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (317069366046028684966494208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((4491086644243814820678547607902551 : Int) * 317069366046028684966494208 + (-40651026445897215228671875 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (1160954557795914949145747607902551 : Int) * 25974322466490669872455205519360000 * 317069366046028684966494208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P00AtanValue.hi)) = N3.frac (1160954557795914949145747607902551) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt79 : (49144035892 : Int) * 25974322466490669872455205519360000 ≤ (1160954557759569624002948604298229 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1160954557759569624002948604298229 : Int) * 1099511627776 < ((49144035892 : Int)+1) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P00AtanValue.lo))) = N3.frac (49144035892) 1099511627776 := root129_rdn_cert (49144035892 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt83 : ((49144035895 : Int)-1) * 25974322466490669872455205519360000 < (1160954557795914949145747607902551 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1160954557795914949145747607902551 : Int) * 1099511627776 ≤ (49144035895 : Int) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P00AtanValue.hi))) = N3.frac (49144035895) 1099511627776 := root129_rup_cert (49144035895 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G026082P00.g.lo = N3.frac (12286008973) (274877906944) := by simp only [q11EdgeS005G026082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (49144035892 : Int) * 274877906944 = (12286008973 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P00AtanValue.lo))) = q11EdgeS005G026082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G026082P00.g.hi = N3.frac (49144035895) (1099511627776) := by simp only [q11EdgeS005G026082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (49144035895 : Int) * 1099511627776 = (49144035895 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G026082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082P00AtanValue.hi))) = q11EdgeS005G026082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G026082P00.l.lo = N3.frac (-733808546439) (2199023255552) := by simp only [q11EdgeS005G026082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-733808546439 : Int) * 2199023255552 = (-733808546439 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P00LogValue.lo) = q11EdgeS005G026082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G026082P00.l.hi = N3.frac (-733808546437) (2199023255552) := by simp only [q11EdgeS005G026082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-733808546437 : Int) * 2199023255552 = (-733808546437 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082P00LogValue.hi) = q11EdgeS005G026082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G026082P00.a.lo = N3.frac (-100055956673) (549755813888) := by simp only [q11EdgeS005G026082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-100055956673 : Int) * 549755813888 = (-100055956673 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G026082P00AtanValue.lo = q11EdgeS005G026082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G026082P00.a.hi = N3.frac (-1563374323) (8589934592) := by simp only [q11EdgeS005G026082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1563374323 : Int) * 8589934592 = (-1563374323 : Int) * 8589934592 := by decide +kernel
  have hBridge115 : q11EdgeS005G026082P00AtanValue.hi = q11EdgeS005G026082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G026082P00_exact : edge (q11EdgeS005G026082X - pinnedEdge 0) q11EdgeS005G026082Y = q11EdgeS005G026082P00 := by
  rw [q11EdgeS005G026082P00U_exact]
  exact q11EdgeS005G026082P00AtU_exact

end Li2Lean.P0.Q11Data
end
