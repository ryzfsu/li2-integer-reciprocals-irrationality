/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G002.Coordinates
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

def q11EdgeS005G002082F02U : Rat := ((1958336101801535334229 : Rat) / 493403098902687605000)
def q11EdgeS005G002082F02LogArgument : Rat := ((4131540894167853385819368544275594739024441 : Rat) / 243446618006775326481245492220636025000000)
def q11EdgeS005G002082F02AtanArgument : Rat := ((1958336101801535334229 : Rat) / 544481961637500000000)
theorem q11EdgeS005G002082F02U_exact : q11EdgeS005G002082X + frequencyEdge 2 = q11EdgeS005G002082F02U := by
  have hBridge1 : q11EdgeS005G002082X = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((724828354544816321729 : Int) * 2 + (5 : Int) * 493403098902687605000) * (493403098902687605000 : Int) = (1958336101801535334229 : Int) * 493403098902687605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082X + frequencyEdge 2) = N3.frac (1958336101801535334229) (493403098902687605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G002082F02U = N3.frac (1958336101801535334229) (493403098902687605000) := by simp only [q11EdgeS005G002082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1958336101801535334229 : Int) * 493403098902687605000 = (1958336101801535334229 : Int) * 493403098902687605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G002082X + frequencyEdge 2) = q11EdgeS005G002082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G002082F02LogArgument_exact : q11EdgeS005G002082F02U ^ 2 + q11EdgeS005G002082Y ^ 2 = q11EdgeS005G002082F02LogArgument := by
  have hBridge1 : q11EdgeS005G002082F02U = N3.frac (1958336101801535334229) (493403098902687605000) := by simp only [q11EdgeS005G002082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1958336101801535334229 : Int) * (1958336101801535334229 : Int) * (243446618006775326481245492220636025000000 : Int) = (3835080287619233364137962294275594739024441 : Int) * 493403098902687605000 * 493403098902687605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F02U * q11EdgeS005G002082F02U) = N3.frac (3835080287619233364137962294275594739024441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F02U ^ 2) = (q11EdgeS005G002082F02U * q11EdgeS005G002082F02U) := pow_two q11EdgeS005G002082F02U
  have hBridge8 : (q11EdgeS005G002082F02U ^ 2) = N3.frac (3835080287619233364137962294275594739024441) (243446618006775326481245492220636025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (9737864720271013059249819688825441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (108896392327500000 : Int) * (108896392327500000 : Int) * (9737864720271013059249819688825441 : Int) = (11858424261944800867256250000000000 : Int) * 98680619780537521 * 98680619780537521 := by decide +kernel
  have hBridge14 : (q11EdgeS005G002082Y * q11EdgeS005G002082Y) = N3.frac (11858424261944800867256250000000000) (9737864720271013059249819688825441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G002082Y ^ 2) = (q11EdgeS005G002082Y * q11EdgeS005G002082Y) := pow_two q11EdgeS005G002082Y
  have hBridge16 : (q11EdgeS005G002082Y ^ 2) = N3.frac (11858424261944800867256250000000000) (9737864720271013059249819688825441) := hBridge15.trans hBridge14
  have hInt17 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9737864720271013059249819688825441 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((3835080287619233364137962294275594739024441 : Int) * 9737864720271013059249819688825441 + (11858424261944800867256250000000000 : Int) * 243446618006775326481245492220636025000000) * (243446618006775326481245492220636025000000 : Int) = (4131540894167853385819368544275594739024441 : Int) * 243446618006775326481245492220636025000000 * 9737864720271013059249819688825441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G002082F02U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = N3.frac (4131540894167853385819368544275594739024441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G002082F02LogArgument = N3.frac (4131540894167853385819368544275594739024441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4131540894167853385819368544275594739024441 : Int) * 243446618006775326481245492220636025000000 = (4131540894167853385819368544275594739024441 : Int) * 243446618006775326481245492220636025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G002082F02U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = q11EdgeS005G002082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G002082F02AtanArgument_exact : q11EdgeS005G002082F02U / q11EdgeS005G002082Y = q11EdgeS005G002082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G002082F02U = N3.frac (1958336101801535334229) (493403098902687605000) := by simp only [q11EdgeS005G002082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (108896392327500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1958336101801535334229 : Int) * 98680619780537521 * (544481961637500000000 : Int) = (1958336101801535334229 : Int) * 493403098902687605000 * (108896392327500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F02U / q11EdgeS005G002082Y) = N3.frac (1958336101801535334229) (544481961637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G002082F02AtanArgument = N3.frac (1958336101801535334229) (544481961637500000000) := by simp only [q11EdgeS005G002082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1958336101801535334229 : Int) * 544481961637500000000 = (1958336101801535334229 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082F02U / q11EdgeS005G002082Y) = q11EdgeS005G002082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G002082F02LogK : Int := 4
def q11EdgeS005G002082F02LogDown : Rat := ((1166240593873 : Rat) / 1099511627776)
def q11EdgeS005G002082F02LogUp : Rat := ((583120296937 : Rat) / 549755813888)
def q11EdgeS005G002082F02LogY : Rat := ((66728966097 : Rat) / 2265752221649)
theorem q11EdgeS005G002082F02LogK_exact : logRed q11EdgeS005G002082F02LogArgument = q11EdgeS005G002082F02LogK := by
  have hBridge1 : q11EdgeS005G002082F02LogArgument = N3.frac (4131540894167853385819368544275594739024441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (243446618006775326481245492220636025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (62079356187767971533839037885806372465161 : Int) * 4131540894167853385819368544275594739024441 + (-1053550880572255047390334272636336512060856 : Int) * 243446618006775326481245492220636025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G002082F02LogArgument.num = (4131540894167853385819368544275594739024441 : Int) ∧ q11EdgeS005G002082F02LogArgument.den = (243446618006775326481245492220636025000000 : Nat) := N3.canonical hInt2 (62079356187767971533839037885806372465161) (-1053550880572255047390334272636336512060856) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4131540894167853385819368544275594739024441 := by decide +kernel
  have hInt6 : (4131540894167853385819368544275594739024441 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4131540894167853385819368544275594739024441 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 243446618006775326481245492220636025000000 := by decide +kernel
  have hInt9 : (243446618006775326481245492220636025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 243446618006775326481245492220636025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3895145888108405223699927875530176400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4131540894167853385819368544275594739024441 : Int) * 1 * (3895145888108405223699927875530176400000000 : Int) = (4131540894167853385819368544275594739024441 : Int) * 243446618006775326481245492220636025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082F02LogArgument / pow2z (4 : Int)) = N3.frac (4131540894167853385819368544275594739024441) (3895145888108405223699927875530176400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3895145888108405223699927875530176400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (4131540894167853385819368544275594739024441 : Int) * 3 ≤ (4 : Int) * 3895145888108405223699927875530176400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G002082F02LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (3895145888108405223699927875530176400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 3895145888108405223699927875530176400000000 ≤ (4131540894167853385819368544275594739024441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G002082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 137 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G002082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G002082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4131540894167853385819368544275594739024441 : Int) - (Nat.log2 243446618006775326481245492220636025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G002082F02LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G002082F02LogDown_exact : rdn (q11EdgeS005G002082F02LogArgument / pow2z q11EdgeS005G002082F02LogK) = q11EdgeS005G002082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G002082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G002082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F02LogArgument = N3.frac (4131540894167853385819368544275594739024441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3895145888108405223699927875530176400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4131540894167853385819368544275594739024441 : Int) * 1 * (3895145888108405223699927875530176400000000 : Int) = (4131540894167853385819368544275594739024441 : Int) * 243446618006775326481245492220636025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F02LogArgument / pow2z q11EdgeS005G002082F02LogK) = N3.frac (4131540894167853385819368544275594739024441) (3895145888108405223699927875530176400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3895145888108405223699927875530176400000000 : Nat) := by decide +kernel
  have hInt17 : (1166240593873 : Int) * 3895145888108405223699927875530176400000000 ≤ (4131540894167853385819368544275594739024441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4131540894167853385819368544275594739024441 : Int) * 1099511627776 < ((1166240593873 : Int)+1) * 3895145888108405223699927875530176400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G002082F02LogArgument / pow2z q11EdgeS005G002082F02LogK)) = N3.frac (1166240593873) 1099511627776 := root129_rdn_cert (1166240593873 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082F02LogDown = N3.frac (1166240593873) (1099511627776) := by simp only [q11EdgeS005G002082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1166240593873 : Int) * 1099511627776 = (1166240593873 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G002082F02LogArgument / pow2z q11EdgeS005G002082F02LogK)) = q11EdgeS005G002082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082F02LogUp_exact : rup (q11EdgeS005G002082F02LogArgument / pow2z q11EdgeS005G002082F02LogK) = q11EdgeS005G002082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G002082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G002082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F02LogArgument = N3.frac (4131540894167853385819368544275594739024441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3895145888108405223699927875530176400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4131540894167853385819368544275594739024441 : Int) * 1 * (3895145888108405223699927875530176400000000 : Int) = (4131540894167853385819368544275594739024441 : Int) * 243446618006775326481245492220636025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F02LogArgument / pow2z q11EdgeS005G002082F02LogK) = N3.frac (4131540894167853385819368544275594739024441) (3895145888108405223699927875530176400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3895145888108405223699927875530176400000000 : Nat) := by decide +kernel
  have hInt17 : ((1166240593874 : Int)-1) * 3895145888108405223699927875530176400000000 < (4131540894167853385819368544275594739024441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4131540894167853385819368544275594739024441 : Int) * 1099511627776 ≤ (1166240593874 : Int) * 3895145888108405223699927875530176400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G002082F02LogArgument / pow2z q11EdgeS005G002082F02LogK)) = N3.frac (1166240593874) 1099511627776 := root129_rup_cert (1166240593874 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082F02LogUp = N3.frac (583120296937) (549755813888) := by simp only [q11EdgeS005G002082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1166240593874 : Int) * 549755813888 = (583120296937 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G002082F02LogArgument / pow2z q11EdgeS005G002082F02LogK)) = q11EdgeS005G002082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082F02LogY_exact : logCoordinate q11EdgeS005G002082F02LogDown = q11EdgeS005G002082F02LogY := by
  have hBridge1 : q11EdgeS005G002082F02LogDown = N3.frac (1166240593873) (1099511627776) := by simp only [q11EdgeS005G002082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1166240593873 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (66728966097 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082F02LogDown - (1 : Rat)) = N3.frac (66728966097) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1166240593873 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2265752221649 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082F02LogDown + (1 : Rat)) = N3.frac (2265752221649) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (66728966097 : Int) * 1099511627776 * (2265752221649 : Int) = (66728966097 : Int) * 1099511627776 * (2265752221649 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G002082F02LogDown - (1 : Rat)) / (q11EdgeS005G002082F02LogDown + (1 : Rat))) = N3.frac (66728966097) (2265752221649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G002082F02LogDown = ((q11EdgeS005G002082F02LogDown - (1 : Rat)) / (q11EdgeS005G002082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G002082F02LogDown = N3.frac (66728966097) (2265752221649) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G002082F02LogY = N3.frac (66728966097) (2265752221649) := by simp only [q11EdgeS005G002082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66728966097 : Int) * 2265752221649 = (66728966097 : Int) * 2265752221649 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G002082F02LogDown = q11EdgeS005G002082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G002082F02LogH0 : Rat := ((196160900406899720602080013848948483832052976611221366338164970624457255383061797927638871217515758687020354750916104010594836 : Rat) / 196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055)
def q11EdgeS005G002082F02LogH1 : Rat := ((38219772971078976050607073187948950062128483004342200909204220079934917620582130778338003657521144727 : Rat) / 114599641823122210041045280897477681087129112598104636772342681960030190504666037699224073907217872165)
def q11EdgeS005G002082F02LogH2 : Rat := ((1489142770050099533019821017828071559663905466120572855469950194950383717536 : Rat) / 7441100608682686263092546630986059088295774496074429726915522968038031668055)
def q11EdgeS005G002082F02LogH3 : Rat := ((41441684120962080882774497612271065277753693342865 : Rat) / 289896080237308982079229310406687208044698013182411)
def q11EdgeS005G002082F02LogH4 : Rat := ((56510039223228542645791892 : Rat) / 508229679860830543203640899)
def q11EdgeS005G002082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082F02LogP1 : Rat := ((4452754916374575413409 : Rat) / 5133633129907379224279201)
def q11EdgeS005G002082F02LogP2 : Rat := ((19827026345297952083079620877618523257001281 : Rat) / 26354189112482634734475391855153382549518001198401)
def q11EdgeS005G002082F02LogP3 : Rat := ((88284889036113686212626337067032735509369731135434731984217576929 : Rat) / 135292738339685204783500847836110165241741354474080540489373144873418757601)
def q11EdgeS005G002082F02LogP4 : Rat := ((393110973697139066626623319190120448254799001823263585872953893786138346705584435640961 : Rat) / 694543283776498242673001702408955642952297652109725071347531405818364790937369925449842872164956801)
def q11EdgeS005G002082F02LogP5 : Rat := ((1750426820810732379545568912046277789430039005933975623835733104429506852866342547904286766903444920469046049 : Rat) / 3565530411749693756257850997607687851286472443806161106407844652136455878335640258403139819940655083289951610836230527796001)
def q11EdgeS005G002082F02LogP6 : Rat := ((7794221632118906558629291464743178817170051884859674641589441680669626416454564969631187195306115069229919720386080933992033071041 : Rat) / 18304125047450526941887092206946346327012898122386510333691857955627646020708940123680061504166631334307216278590330930522472714410861217274395275201)
theorem q11EdgeS005G002082F02LogH6_exact : hsum (q11EdgeS005G002082F02LogY ^ 2) 6 0 = q11EdgeS005G002082F02LogH6 := by
  have hBridge1 : q11EdgeS005G002082F02LogY = N3.frac (66728966097) (2265752221649) := by simp only [q11EdgeS005G002082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (66728966097 : Int) * (66728966097 : Int) * (5133633129907379224279201 : Int) = (4452754916374575413409 : Int) * 2265752221649 * 2265752221649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) = N3.frac (4452754916374575413409) (5133633129907379224279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F02LogY ^ 2) = (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) := pow_two q11EdgeS005G002082F02LogY
  have hBridge8 : (q11EdgeS005G002082F02LogY ^ 2) = N3.frac (4452754916374575413409) (5133633129907379224279201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G002082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G002082F02LogH5_exact : hsum (q11EdgeS005G002082F02LogY ^ 2) 5 1 = q11EdgeS005G002082F02LogH5 := by
  have hBridge1 : q11EdgeS005G002082F02LogY = N3.frac (66728966097) (2265752221649) := by simp only [q11EdgeS005G002082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (66728966097 : Int) * (66728966097 : Int) * (5133633129907379224279201 : Int) = (4452754916374575413409 : Int) * 2265752221649 * 2265752221649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) = N3.frac (4452754916374575413409) (5133633129907379224279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F02LogY ^ 2) = (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) := pow_two q11EdgeS005G002082F02LogY
  have hBridge8 : (q11EdgeS005G002082F02LogY ^ 2) = N3.frac (4452754916374575413409) (5133633129907379224279201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4452754916374575413409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5133633129907379224279201 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH6)) = q11EdgeS005G002082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F02LogY ^ 2) 5 0 q11EdgeS005G002082F02LogH6 q11EdgeS005G002082F02LogH5 q11EdgeS005G002082F02LogH6_exact hBridge32
theorem q11EdgeS005G002082F02LogH4_exact : hsum (q11EdgeS005G002082F02LogY ^ 2) 4 2 = q11EdgeS005G002082F02LogH4 := by
  have hBridge1 : q11EdgeS005G002082F02LogY = N3.frac (66728966097) (2265752221649) := by simp only [q11EdgeS005G002082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (66728966097 : Int) * (66728966097 : Int) * (5133633129907379224279201 : Int) = (4452754916374575413409 : Int) * 2265752221649 * 2265752221649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) = N3.frac (4452754916374575413409) (5133633129907379224279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F02LogY ^ 2) = (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) := pow_two q11EdgeS005G002082F02LogY
  have hBridge8 : (q11EdgeS005G002082F02LogY ^ 2) = N3.frac (4452754916374575413409) (5133633129907379224279201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F02LogH4 = N3.frac (56510039223228542645791892) (508229679860830543203640899) := by simp only [q11EdgeS005G002082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (56469964428981171467071211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4452754916374575413409 : Int) * (1 : Int) * (56469964428981171467071211 : Int) = (4452754916374575413409 : Int) * 5133633129907379224279201 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH5) = N3.frac (4452754916374575413409) (56469964428981171467071211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56469964428981171467071211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (508229679860830543203640899 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 56469964428981171467071211 + (4452754916374575413409 : Int) * 9) * (508229679860830543203640899 : Int) = (56510039223228542645791892 : Int) * 9 * 56469964428981171467071211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH5)) = N3.frac (56510039223228542645791892) (508229679860830543203640899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (508229679860830543203640899 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (508229679860830543203640899 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (56510039223228542645791892 : Int) * 508229679860830543203640899 = (56510039223228542645791892 : Int) * 508229679860830543203640899 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH5)) = q11EdgeS005G002082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F02LogY ^ 2) 4 1 q11EdgeS005G002082F02LogH5 q11EdgeS005G002082F02LogH4 q11EdgeS005G002082F02LogH5_exact hBridge32
theorem q11EdgeS005G002082F02LogH3_exact : hsum (q11EdgeS005G002082F02LogY ^ 2) 3 3 = q11EdgeS005G002082F02LogH3 := by
  have hBridge1 : q11EdgeS005G002082F02LogY = N3.frac (66728966097) (2265752221649) := by simp only [q11EdgeS005G002082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (66728966097 : Int) * (66728966097 : Int) * (5133633129907379224279201 : Int) = (4452754916374575413409 : Int) * 2265752221649 * 2265752221649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) = N3.frac (4452754916374575413409) (5133633129907379224279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F02LogY ^ 2) = (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) := pow_two q11EdgeS005G002082F02LogY
  have hBridge8 : (q11EdgeS005G002082F02LogY ^ 2) = N3.frac (4452754916374575413409) (5133633129907379224279201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F02LogH3 = N3.frac (41441684120962080882774497612271065277753693342865) (289896080237308982079229310406687208044698013182411) := by simp only [q11EdgeS005G002082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F02LogH4 = N3.frac (56510039223228542645791892) (508229679860830543203640899) := by simp only [q11EdgeS005G002082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (508229679860830543203640899 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (289896080237308982079229310406687208044698013182411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4452754916374575413409 : Int) * (56510039223228542645791892 : Int) * (289896080237308982079229310406687208044698013182411 : Int) = (27958372775083442884596125601464128511120031092 : Int) * 5133633129907379224279201 * 508229679860830543203640899 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH4) = N3.frac (27958372775083442884596125601464128511120031092) (289896080237308982079229310406687208044698013182411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (289896080237308982079229310406687208044698013182411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (289896080237308982079229310406687208044698013182411 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 289896080237308982079229310406687208044698013182411 + (27958372775083442884596125601464128511120031092 : Int) * 7) * (289896080237308982079229310406687208044698013182411 : Int) = (41441684120962080882774497612271065277753693342865 : Int) * 7 * 289896080237308982079229310406687208044698013182411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH4)) = N3.frac (41441684120962080882774497612271065277753693342865) (289896080237308982079229310406687208044698013182411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (289896080237308982079229310406687208044698013182411 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (289896080237308982079229310406687208044698013182411 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (41441684120962080882774497612271065277753693342865 : Int) * 289896080237308982079229310406687208044698013182411 = (41441684120962080882774497612271065277753693342865 : Int) * 289896080237308982079229310406687208044698013182411 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH4)) = q11EdgeS005G002082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F02LogY ^ 2) 3 2 q11EdgeS005G002082F02LogH4 q11EdgeS005G002082F02LogH3 q11EdgeS005G002082F02LogH4_exact hBridge32
theorem q11EdgeS005G002082F02LogH2_exact : hsum (q11EdgeS005G002082F02LogY ^ 2) 2 4 = q11EdgeS005G002082F02LogH2 := by
  have hBridge1 : q11EdgeS005G002082F02LogY = N3.frac (66728966097) (2265752221649) := by simp only [q11EdgeS005G002082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (66728966097 : Int) * (66728966097 : Int) * (5133633129907379224279201 : Int) = (4452754916374575413409 : Int) * 2265752221649 * 2265752221649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) = N3.frac (4452754916374575413409) (5133633129907379224279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F02LogY ^ 2) = (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) := pow_two q11EdgeS005G002082F02LogY
  have hBridge8 : (q11EdgeS005G002082F02LogY ^ 2) = N3.frac (4452754916374575413409) (5133633129907379224279201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F02LogH2 = N3.frac (1489142770050099533019821017828071559663905466120572855469950194950383717536) (7441100608682686263092546630986059088295774496074429726915522968038031668055) := by simp only [q11EdgeS005G002082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F02LogH3 = N3.frac (41441684120962080882774497612271065277753693342865) (289896080237308982079229310406687208044698013182411) := by simp only [q11EdgeS005G002082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (289896080237308982079229310406687208044698013182411 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1488220121736537252618509326197211817659154899214885945383104593607606333611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4452754916374575413409 : Int) * (41441684120962080882774497612271065277753693342865 : Int) * (1488220121736537252618509326197211817659154899214885945383104593607606333611 : Int) = (184529662712456080262338326171948400950113381137382017369120268555476785 : Int) * 5133633129907379224279201 * 289896080237308982079229310406687208044698013182411 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH3) = N3.frac (184529662712456080262338326171948400950113381137382017369120268555476785) (1488220121736537252618509326197211817659154899214885945383104593607606333611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1488220121736537252618509326197211817659154899214885945383104593607606333611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7441100608682686263092546630986059088295774496074429726915522968038031668055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1488220121736537252618509326197211817659154899214885945383104593607606333611 + (184529662712456080262338326171948400950113381137382017369120268555476785 : Int) * 5) * (7441100608682686263092546630986059088295774496074429726915522968038031668055 : Int) = (1489142770050099533019821017828071559663905466120572855469950194950383717536 : Int) * 5 * 1488220121736537252618509326197211817659154899214885945383104593607606333611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH3)) = N3.frac (1489142770050099533019821017828071559663905466120572855469950194950383717536) (7441100608682686263092546630986059088295774496074429726915522968038031668055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7441100608682686263092546630986059088295774496074429726915522968038031668055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7441100608682686263092546630986059088295774496074429726915522968038031668055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1489142770050099533019821017828071559663905466120572855469950194950383717536 : Int) * 7441100608682686263092546630986059088295774496074429726915522968038031668055 = (1489142770050099533019821017828071559663905466120572855469950194950383717536 : Int) * 7441100608682686263092546630986059088295774496074429726915522968038031668055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH3)) = q11EdgeS005G002082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F02LogY ^ 2) 2 3 q11EdgeS005G002082F02LogH3 q11EdgeS005G002082F02LogH2 q11EdgeS005G002082F02LogH3_exact hBridge32
theorem q11EdgeS005G002082F02LogH1_exact : hsum (q11EdgeS005G002082F02LogY ^ 2) 1 5 = q11EdgeS005G002082F02LogH1 := by
  have hBridge1 : q11EdgeS005G002082F02LogY = N3.frac (66728966097) (2265752221649) := by simp only [q11EdgeS005G002082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (66728966097 : Int) * (66728966097 : Int) * (5133633129907379224279201 : Int) = (4452754916374575413409 : Int) * 2265752221649 * 2265752221649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) = N3.frac (4452754916374575413409) (5133633129907379224279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F02LogY ^ 2) = (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) := pow_two q11EdgeS005G002082F02LogY
  have hBridge8 : (q11EdgeS005G002082F02LogY ^ 2) = N3.frac (4452754916374575413409) (5133633129907379224279201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F02LogH1 = N3.frac (38219772971078976050607073187948950062128483004342200909204220079934917620582130778338003657521144727) (114599641823122210041045280897477681087129112598104636772342681960030190504666037699224073907217872165) := by simp only [q11EdgeS005G002082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F02LogH2 = N3.frac (1489142770050099533019821017828071559663905466120572855469950194950383717536) (7441100608682686263092546630986059088295774496074429726915522968038031668055) := by simp only [q11EdgeS005G002082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7441100608682686263092546630986059088295774496074429726915522968038031668055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38199880607707403347015093632492560362376370866034878924114227320010063501555345899741357969072624055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4452754916374575413409 : Int) * (1489142770050099533019821017828071559663905466120572855469950194950383717536 : Int) * (38199880607707403347015093632492560362376370866034878924114227320010063501555345899741357969072624055 : Int) = (6630787790524234530659851818796566584037379435773995029997586641618039675594959532215229482840224 : Int) * 5133633129907379224279201 * 7441100608682686263092546630986059088295774496074429726915522968038031668055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH2) = N3.frac (6630787790524234530659851818796566584037379435773995029997586641618039675594959532215229482840224) (38199880607707403347015093632492560362376370866034878924114227320010063501555345899741357969072624055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38199880607707403347015093632492560362376370866034878924114227320010063501555345899741357969072624055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (114599641823122210041045280897477681087129112598104636772342681960030190504666037699224073907217872165 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38199880607707403347015093632492560362376370866034878924114227320010063501555345899741357969072624055 + (6630787790524234530659851818796566584037379435773995029997586641618039675594959532215229482840224 : Int) * 3) * (114599641823122210041045280897477681087129112598104636772342681960030190504666037699224073907217872165 : Int) = (38219772971078976050607073187948950062128483004342200909204220079934917620582130778338003657521144727 : Int) * 3 * 38199880607707403347015093632492560362376370866034878924114227320010063501555345899741357969072624055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH2)) = N3.frac (38219772971078976050607073187948950062128483004342200909204220079934917620582130778338003657521144727) (114599641823122210041045280897477681087129112598104636772342681960030190504666037699224073907217872165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114599641823122210041045280897477681087129112598104636772342681960030190504666037699224073907217872165 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (114599641823122210041045280897477681087129112598104636772342681960030190504666037699224073907217872165 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38219772971078976050607073187948950062128483004342200909204220079934917620582130778338003657521144727 : Int) * 114599641823122210041045280897477681087129112598104636772342681960030190504666037699224073907217872165 = (38219772971078976050607073187948950062128483004342200909204220079934917620582130778338003657521144727 : Int) * 114599641823122210041045280897477681087129112598104636772342681960030190504666037699224073907217872165 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH2)) = q11EdgeS005G002082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F02LogY ^ 2) 1 4 q11EdgeS005G002082F02LogH2 q11EdgeS005G002082F02LogH1 q11EdgeS005G002082F02LogH2_exact hBridge32
theorem q11EdgeS005G002082F02LogH0_exact : hsum (q11EdgeS005G002082F02LogY ^ 2) 0 6 = q11EdgeS005G002082F02LogH0 := by
  have hBridge1 : q11EdgeS005G002082F02LogY = N3.frac (66728966097) (2265752221649) := by simp only [q11EdgeS005G002082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (66728966097 : Int) * (66728966097 : Int) * (5133633129907379224279201 : Int) = (4452754916374575413409 : Int) * 2265752221649 * 2265752221649 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) = N3.frac (4452754916374575413409) (5133633129907379224279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F02LogY ^ 2) = (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) := pow_two q11EdgeS005G002082F02LogY
  have hBridge8 : (q11EdgeS005G002082F02LogY ^ 2) = N3.frac (4452754916374575413409) (5133633129907379224279201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F02LogH0 = N3.frac (196160900406899720602080013848948483832052976611221366338164970624457255383061797927638871217515758687020354750916104010594836) (196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055) := by simp only [q11EdgeS005G002082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F02LogH1 = N3.frac (38219772971078976050607073187948950062128483004342200909204220079934917620582130778338003657521144727) (114599641823122210041045280897477681087129112598104636772342681960030190504666037699224073907217872165) := by simp only [q11EdgeS005G002082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (114599641823122210041045280897477681087129112598104636772342681960030190504666037699224073907217872165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4452754916374575413409 : Int) * (38219772971078976050607073187948950062128483004342200909204220079934917620582130778338003657521144727 : Int) * (196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055 : Int) = (56727760666564007898208980525652011296992201882505485733514756952182074601583715466181120779729106073016154923424981814781 : Int) * 5133633129907379224279201 * 114599641823122210041045280897477681087129112598104636772342681960030190504666037699224073907217872165 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH1) = N3.frac (56727760666564007898208980525652011296992201882505485733514756952182074601583715466181120779729106073016154923424981814781) (196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055 + (56727760666564007898208980525652011296992201882505485733514756952182074601583715466181120779729106073016154923424981814781 : Int) * 1) * (196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055 : Int) = (196160900406899720602080013848948483832052976611221366338164970624457255383061797927638871217515758687020354750916104010594836 : Int) * 1 * 196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH1)) = N3.frac (196160900406899720602080013848948483832052976611221366338164970624457255383061797927638871217515758687020354750916104010594836) (196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (196160900406899720602080013848948483832052976611221366338164970624457255383061797927638871217515758687020354750916104010594836 : Int) * 196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055 = (196160900406899720602080013848948483832052976611221366338164970624457255383061797927638871217515758687020354750916104010594836 : Int) * 196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082F02LogY ^ 2) * q11EdgeS005G002082F02LogH1)) = q11EdgeS005G002082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F02LogY ^ 2) 0 5 q11EdgeS005G002082F02LogH1 q11EdgeS005G002082F02LogH0 q11EdgeS005G002082F02LogH1_exact hBridge32
theorem q11EdgeS005G002082F02LogP0_exact : (q11EdgeS005G002082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G002082F02LogP0 := by
  have hBridge1 : q11EdgeS005G002082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G002082F02LogP1_exact : (q11EdgeS005G002082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G002082F02LogP1 := by
  have hBridge1 : q11EdgeS005G002082F02LogP1 = N3.frac (4452754916374575413409) (5133633129907379224279201) := by simp only [q11EdgeS005G002082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F02LogY = N3.frac (66728966097) (2265752221649) := by simp only [q11EdgeS005G002082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (66728966097 : Int) * (66728966097 : Int) * (5133633129907379224279201 : Int) = (4452754916374575413409 : Int) * 2265752221649 * 2265752221649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) = N3.frac (4452754916374575413409) (5133633129907379224279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F02LogY ^ 2) = (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) := pow_two q11EdgeS005G002082F02LogY
  have hBridge10 : (q11EdgeS005G002082F02LogY ^ 2) = N3.frac (4452754916374575413409) (5133633129907379224279201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4452754916374575413409 : Int) * (5133633129907379224279201 : Int) = (4452754916374575413409 : Int) * 1 * 5133633129907379224279201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F02LogP0 * (q11EdgeS005G002082F02LogY ^ 2)) = N3.frac (4452754916374575413409) (5133633129907379224279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4452754916374575413409 : Int) * 5133633129907379224279201 = (4452754916374575413409 : Int) * 5133633129907379224279201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F02LogP0 * (q11EdgeS005G002082F02LogY ^ 2)) = q11EdgeS005G002082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F02LogY ^ 2) 0 q11EdgeS005G002082F02LogP0 q11EdgeS005G002082F02LogP1 q11EdgeS005G002082F02LogP0_exact hBridge19
theorem q11EdgeS005G002082F02LogP2_exact : (q11EdgeS005G002082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G002082F02LogP2 := by
  have hBridge1 : q11EdgeS005G002082F02LogP2 = N3.frac (19827026345297952083079620877618523257001281) (26354189112482634734475391855153382549518001198401) := by simp only [q11EdgeS005G002082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F02LogP1 = N3.frac (4452754916374575413409) (5133633129907379224279201) := by simp only [q11EdgeS005G002082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F02LogY = N3.frac (66728966097) (2265752221649) := by simp only [q11EdgeS005G002082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (66728966097 : Int) * (66728966097 : Int) * (5133633129907379224279201 : Int) = (4452754916374575413409 : Int) * 2265752221649 * 2265752221649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) = N3.frac (4452754916374575413409) (5133633129907379224279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F02LogY ^ 2) = (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) := pow_two q11EdgeS005G002082F02LogY
  have hBridge10 : (q11EdgeS005G002082F02LogY ^ 2) = N3.frac (4452754916374575413409) (5133633129907379224279201) := hBridge9.trans hBridge8
  have hInt11 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26354189112482634734475391855153382549518001198401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4452754916374575413409 : Int) * (4452754916374575413409 : Int) * (26354189112482634734475391855153382549518001198401 : Int) = (19827026345297952083079620877618523257001281 : Int) * 5133633129907379224279201 * 5133633129907379224279201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F02LogP1 * (q11EdgeS005G002082F02LogY ^ 2)) = N3.frac (19827026345297952083079620877618523257001281) (26354189112482634734475391855153382549518001198401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26354189112482634734475391855153382549518001198401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (26354189112482634734475391855153382549518001198401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19827026345297952083079620877618523257001281 : Int) * 26354189112482634734475391855153382549518001198401 = (19827026345297952083079620877618523257001281 : Int) * 26354189112482634734475391855153382549518001198401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F02LogP1 * (q11EdgeS005G002082F02LogY ^ 2)) = q11EdgeS005G002082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F02LogY ^ 2) 1 q11EdgeS005G002082F02LogP1 q11EdgeS005G002082F02LogP2 q11EdgeS005G002082F02LogP1_exact hBridge19
theorem q11EdgeS005G002082F02LogP3_exact : (q11EdgeS005G002082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G002082F02LogP3 := by
  have hBridge1 : q11EdgeS005G002082F02LogP3 = N3.frac (88284889036113686212626337067032735509369731135434731984217576929) (135292738339685204783500847836110165241741354474080540489373144873418757601) := by simp only [q11EdgeS005G002082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F02LogP2 = N3.frac (19827026345297952083079620877618523257001281) (26354189112482634734475391855153382549518001198401) := by simp only [q11EdgeS005G002082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F02LogY = N3.frac (66728966097) (2265752221649) := by simp only [q11EdgeS005G002082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (66728966097 : Int) * (66728966097 : Int) * (5133633129907379224279201 : Int) = (4452754916374575413409 : Int) * 2265752221649 * 2265752221649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) = N3.frac (4452754916374575413409) (5133633129907379224279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F02LogY ^ 2) = (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) := pow_two q11EdgeS005G002082F02LogY
  have hBridge10 : (q11EdgeS005G002082F02LogY ^ 2) = N3.frac (4452754916374575413409) (5133633129907379224279201) := hBridge9.trans hBridge8
  have hInt11 : (26354189112482634734475391855153382549518001198401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (135292738339685204783500847836110165241741354474080540489373144873418757601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (19827026345297952083079620877618523257001281 : Int) * (4452754916374575413409 : Int) * (135292738339685204783500847836110165241741354474080540489373144873418757601 : Int) = (88284889036113686212626337067032735509369731135434731984217576929 : Int) * 26354189112482634734475391855153382549518001198401 * 5133633129907379224279201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F02LogP2 * (q11EdgeS005G002082F02LogY ^ 2)) = N3.frac (88284889036113686212626337067032735509369731135434731984217576929) (135292738339685204783500847836110165241741354474080540489373144873418757601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (135292738339685204783500847836110165241741354474080540489373144873418757601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (135292738339685204783500847836110165241741354474080540489373144873418757601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (88284889036113686212626337067032735509369731135434731984217576929 : Int) * 135292738339685204783500847836110165241741354474080540489373144873418757601 = (88284889036113686212626337067032735509369731135434731984217576929 : Int) * 135292738339685204783500847836110165241741354474080540489373144873418757601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F02LogP2 * (q11EdgeS005G002082F02LogY ^ 2)) = q11EdgeS005G002082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F02LogY ^ 2) 2 q11EdgeS005G002082F02LogP2 q11EdgeS005G002082F02LogP3 q11EdgeS005G002082F02LogP2_exact hBridge19
theorem q11EdgeS005G002082F02LogP4_exact : (q11EdgeS005G002082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G002082F02LogP4 := by
  have hBridge1 : q11EdgeS005G002082F02LogP4 = N3.frac (393110973697139066626623319190120448254799001823263585872953893786138346705584435640961) (694543283776498242673001702408955642952297652109725071347531405818364790937369925449842872164956801) := by simp only [q11EdgeS005G002082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F02LogP3 = N3.frac (88284889036113686212626337067032735509369731135434731984217576929) (135292738339685204783500847836110165241741354474080540489373144873418757601) := by simp only [q11EdgeS005G002082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F02LogY = N3.frac (66728966097) (2265752221649) := by simp only [q11EdgeS005G002082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (66728966097 : Int) * (66728966097 : Int) * (5133633129907379224279201 : Int) = (4452754916374575413409 : Int) * 2265752221649 * 2265752221649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) = N3.frac (4452754916374575413409) (5133633129907379224279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F02LogY ^ 2) = (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) := pow_two q11EdgeS005G002082F02LogY
  have hBridge10 : (q11EdgeS005G002082F02LogY ^ 2) = N3.frac (4452754916374575413409) (5133633129907379224279201) := hBridge9.trans hBridge8
  have hInt11 : (135292738339685204783500847836110165241741354474080540489373144873418757601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (694543283776498242673001702408955642952297652109725071347531405818364790937369925449842872164956801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (88284889036113686212626337067032735509369731135434731984217576929 : Int) * (4452754916374575413409 : Int) * (694543283776498242673001702408955642952297652109725071347531405818364790937369925449842872164956801 : Int) = (393110973697139066626623319190120448254799001823263585872953893786138346705584435640961 : Int) * 135292738339685204783500847836110165241741354474080540489373144873418757601 * 5133633129907379224279201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F02LogP3 * (q11EdgeS005G002082F02LogY ^ 2)) = N3.frac (393110973697139066626623319190120448254799001823263585872953893786138346705584435640961) (694543283776498242673001702408955642952297652109725071347531405818364790937369925449842872164956801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (694543283776498242673001702408955642952297652109725071347531405818364790937369925449842872164956801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (694543283776498242673001702408955642952297652109725071347531405818364790937369925449842872164956801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (393110973697139066626623319190120448254799001823263585872953893786138346705584435640961 : Int) * 694543283776498242673001702408955642952297652109725071347531405818364790937369925449842872164956801 = (393110973697139066626623319190120448254799001823263585872953893786138346705584435640961 : Int) * 694543283776498242673001702408955642952297652109725071347531405818364790937369925449842872164956801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F02LogP3 * (q11EdgeS005G002082F02LogY ^ 2)) = q11EdgeS005G002082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F02LogY ^ 2) 3 q11EdgeS005G002082F02LogP3 q11EdgeS005G002082F02LogP4 q11EdgeS005G002082F02LogP3_exact hBridge19
theorem q11EdgeS005G002082F02LogP5_exact : (q11EdgeS005G002082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G002082F02LogP5 := by
  have hBridge1 : q11EdgeS005G002082F02LogP5 = N3.frac (1750426820810732379545568912046277789430039005933975623835733104429506852866342547904286766903444920469046049) (3565530411749693756257850997607687851286472443806161106407844652136455878335640258403139819940655083289951610836230527796001) := by simp only [q11EdgeS005G002082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F02LogP4 = N3.frac (393110973697139066626623319190120448254799001823263585872953893786138346705584435640961) (694543283776498242673001702408955642952297652109725071347531405818364790937369925449842872164956801) := by simp only [q11EdgeS005G002082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F02LogY = N3.frac (66728966097) (2265752221649) := by simp only [q11EdgeS005G002082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (66728966097 : Int) * (66728966097 : Int) * (5133633129907379224279201 : Int) = (4452754916374575413409 : Int) * 2265752221649 * 2265752221649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) = N3.frac (4452754916374575413409) (5133633129907379224279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F02LogY ^ 2) = (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) := pow_two q11EdgeS005G002082F02LogY
  have hBridge10 : (q11EdgeS005G002082F02LogY ^ 2) = N3.frac (4452754916374575413409) (5133633129907379224279201) := hBridge9.trans hBridge8
  have hInt11 : (694543283776498242673001702408955642952297652109725071347531405818364790937369925449842872164956801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3565530411749693756257850997607687851286472443806161106407844652136455878335640258403139819940655083289951610836230527796001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (393110973697139066626623319190120448254799001823263585872953893786138346705584435640961 : Int) * (4452754916374575413409 : Int) * (3565530411749693756257850997607687851286472443806161106407844652136455878335640258403139819940655083289951610836230527796001 : Int) = (1750426820810732379545568912046277789430039005933975623835733104429506852866342547904286766903444920469046049 : Int) * 694543283776498242673001702408955642952297652109725071347531405818364790937369925449842872164956801 * 5133633129907379224279201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F02LogP4 * (q11EdgeS005G002082F02LogY ^ 2)) = N3.frac (1750426820810732379545568912046277789430039005933975623835733104429506852866342547904286766903444920469046049) (3565530411749693756257850997607687851286472443806161106407844652136455878335640258403139819940655083289951610836230527796001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3565530411749693756257850997607687851286472443806161106407844652136455878335640258403139819940655083289951610836230527796001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3565530411749693756257850997607687851286472443806161106407844652136455878335640258403139819940655083289951610836230527796001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1750426820810732379545568912046277789430039005933975623835733104429506852866342547904286766903444920469046049 : Int) * 3565530411749693756257850997607687851286472443806161106407844652136455878335640258403139819940655083289951610836230527796001 = (1750426820810732379545568912046277789430039005933975623835733104429506852866342547904286766903444920469046049 : Int) * 3565530411749693756257850997607687851286472443806161106407844652136455878335640258403139819940655083289951610836230527796001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F02LogP4 * (q11EdgeS005G002082F02LogY ^ 2)) = q11EdgeS005G002082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F02LogY ^ 2) 4 q11EdgeS005G002082F02LogP4 q11EdgeS005G002082F02LogP5 q11EdgeS005G002082F02LogP4_exact hBridge19
theorem q11EdgeS005G002082F02LogP6_exact : (q11EdgeS005G002082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G002082F02LogP6 := by
  have hBridge1 : q11EdgeS005G002082F02LogP6 = N3.frac (7794221632118906558629291464743178817170051884859674641589441680669626416454564969631187195306115069229919720386080933992033071041) (18304125047450526941887092206946346327012898122386510333691857955627646020708940123680061504166631334307216278590330930522472714410861217274395275201) := by simp only [q11EdgeS005G002082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F02LogP5 = N3.frac (1750426820810732379545568912046277789430039005933975623835733104429506852866342547904286766903444920469046049) (3565530411749693756257850997607687851286472443806161106407844652136455878335640258403139819940655083289951610836230527796001) := by simp only [q11EdgeS005G002082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F02LogY = N3.frac (66728966097) (2265752221649) := by simp only [q11EdgeS005G002082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (66728966097 : Int) * (66728966097 : Int) * (5133633129907379224279201 : Int) = (4452754916374575413409 : Int) * 2265752221649 * 2265752221649 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) = N3.frac (4452754916374575413409) (5133633129907379224279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F02LogY ^ 2) = (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) := pow_two q11EdgeS005G002082F02LogY
  have hBridge10 : (q11EdgeS005G002082F02LogY ^ 2) = N3.frac (4452754916374575413409) (5133633129907379224279201) := hBridge9.trans hBridge8
  have hInt11 : (3565530411749693756257850997607687851286472443806161106407844652136455878335640258403139819940655083289951610836230527796001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18304125047450526941887092206946346327012898122386510333691857955627646020708940123680061504166631334307216278590330930522472714410861217274395275201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1750426820810732379545568912046277789430039005933975623835733104429506852866342547904286766903444920469046049 : Int) * (4452754916374575413409 : Int) * (18304125047450526941887092206946346327012898122386510333691857955627646020708940123680061504166631334307216278590330930522472714410861217274395275201 : Int) = (7794221632118906558629291464743178817170051884859674641589441680669626416454564969631187195306115069229919720386080933992033071041 : Int) * 3565530411749693756257850997607687851286472443806161106407844652136455878335640258403139819940655083289951610836230527796001 * 5133633129907379224279201 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F02LogP5 * (q11EdgeS005G002082F02LogY ^ 2)) = N3.frac (7794221632118906558629291464743178817170051884859674641589441680669626416454564969631187195306115069229919720386080933992033071041) (18304125047450526941887092206946346327012898122386510333691857955627646020708940123680061504166631334307216278590330930522472714410861217274395275201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18304125047450526941887092206946346327012898122386510333691857955627646020708940123680061504166631334307216278590330930522472714410861217274395275201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18304125047450526941887092206946346327012898122386510333691857955627646020708940123680061504166631334307216278590330930522472714410861217274395275201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7794221632118906558629291464743178817170051884859674641589441680669626416454564969631187195306115069229919720386080933992033071041 : Int) * 18304125047450526941887092206946346327012898122386510333691857955627646020708940123680061504166631334307216278590330930522472714410861217274395275201 = (7794221632118906558629291464743178817170051884859674641589441680669626416454564969631187195306115069229919720386080933992033071041 : Int) * 18304125047450526941887092206946346327012898122386510333691857955627646020708940123680061504166631334307216278590330930522472714410861217274395275201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F02LogP5 * (q11EdgeS005G002082F02LogY ^ 2)) = q11EdgeS005G002082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F02LogY ^ 2) 5 q11EdgeS005G002082F02LogP5 q11EdgeS005G002082F02LogP6 q11EdgeS005G002082F02LogP5_exact hBridge19
def q11EdgeS005G002082F02LogPositive : QI := ⟨((3113275996135 : Rat) / 1099511627776), ((3113275996137 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G002082F02LogPositive_exact : logPos q11EdgeS005G002082F02LogArgument q11EdgeS005G002082F02LogK = q11EdgeS005G002082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G002082F02LogArgument q11EdgeS005G002082F02LogK q11EdgeS005G002082F02LogDown q11EdgeS005G002082F02LogUp q11EdgeS005G002082F02LogY q11EdgeS005G002082F02LogH0 q11EdgeS005G002082F02LogP6 q11EdgeS005G002082F02LogPositive
    q11EdgeS005G002082F02LogDown_exact q11EdgeS005G002082F02LogUp_exact q11EdgeS005G002082F02LogY_exact q11EdgeS005G002082F02LogH0_exact q11EdgeS005G002082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F02LogDown = N3.frac (1166240593873) (1099511627776) := by simp only [q11EdgeS005G002082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082F02LogUp = N3.frac (583120296937) (549755813888) := by simp only [q11EdgeS005G002082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082F02LogY = N3.frac (66728966097) (2265752221649) := by simp only [q11EdgeS005G002082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G002082F02LogH0 = N3.frac (196160900406899720602080013848948483832052976611221366338164970624457255383061797927638871217515758687020354750916104010594836) (196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055) := by simp only [q11EdgeS005G002082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082F02LogP6 = N3.frac (7794221632118906558629291464743178817170051884859674641589441680669626416454564969631187195306115069229919720386080933992033071041) (18304125047450526941887092206946346327012898122386510333691857955627646020708940123680061504166631334307216278590330930522472714410861217274395275201) := by simp only [q11EdgeS005G002082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1166240593873 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G002082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2265752221649 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2265752221649 ≤ (66728966097 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G002082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (444323464847841829884513538688041635324593763426171530999667445075291116435422341018556716845924439746534814905944256957997781226430410695 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (66728966097 : Int) * (196160900406899720602080013848948483832052976611221366338164970624457255383061797927638871217515758687020354750916104010594836 : Int) * (444323464847841829884513538688041635324593763426171530999667445075291116435422341018556716845924439746534814905944256957997781226430410695 : Int) = (13089614072809004960934969671807773856728615718198124504141427361992409113482001461969279096732958173989414486122793584214308540247275092 : Int) * 2265752221649 * 196104172646233156594181804868422831820755984409338860852431455867505073308460214212172690096736029580947338595992679028780055 := by decide +kernel
  have hBridge21 : (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogH0) = N3.frac (13089614072809004960934969671807773856728615718198124504141427361992409113482001461969279096732958173989414486122793584214308540247275092) (444323464847841829884513538688041635324593763426171530999667445075291116435422341018556716845924439746534814905944256957997781226430410695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (444323464847841829884513538688041635324593763426171530999667445075291116435422341018556716845924439746534814905944256957997781226430410695 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (444323464847841829884513538688041635324593763426171530999667445075291116435422341018556716845924439746534814905944256957997781226430410695 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (13089614072809004960934969671807773856728615718198124504141427361992409113482001461969279096732958173989414486122793584214308540247275092 : Int) * (444323464847841829884513538688041635324593763426171530999667445075291116435422341018556716845924439746534814905944256957997781226430410695 : Int) = (26179228145618009921869939343615547713457231436396249008282854723984818226964002923938558193465916347978828972245587168428617080494550184 : Int) * 1 * 444323464847841829884513538688041635324593763426171530999667445075291116435422341018556716845924439746534814905944256957997781226430410695 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogH0)) = N3.frac (26179228145618009921869939343615547713457231436396249008282854723984818226964002923938558193465916347978828972245587168428617080494550184) (444323464847841829884513538688041635324593763426171530999667445075291116435422341018556716845924439746534814905944256957997781226430410695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (18304125047450526941887092206946346327012898122386510333691857955627646020708940123680061504166631334307216278590330930522472714410861217274395275201 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (41472611991602138961996409084405198660572844982675336490430623499145874233625435347224216186750505615998912515508780419761414016997392301214873591229654505026449 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (66728966097 : Int) * (7794221632118906558629291464743178817170051884859674641589441680669626416454564969631187195306115069229919720386080933992033071041 : Int) * (41472611991602138961996409084405198660572844982675336490430623499145874233625435347224216186750505615998912515508780419761414016997392301214873591229654505026449 : Int) = (520100351042166522023484932941979050102948953708532176761072480102562201401252268799403324949442269991424120919674514395052469665597681496977 : Int) * 2265752221649 * 18304125047450526941887092206946346327012898122386510333691857955627646020708940123680061504166631334307216278590330930522472714410861217274395275201 := by decide +kernel
  have hBridge31 : (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogP6) = N3.frac (520100351042166522023484932941979050102948953708532176761072480102562201401252268799403324949442269991424120919674514395052469665597681496977) (41472611991602138961996409084405198660572844982675336490430623499145874233625435347224216186750505615998912515508780419761414016997392301214873591229654505026449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2265752221649 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (66728966097 : Int) * (66728966097 : Int) * (5133633129907379224279201 : Int) = (4452754916374575413409 : Int) * 2265752221649 * 2265752221649 := by decide +kernel
  have hBridge36 : (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) = N3.frac (4452754916374575413409) (5133633129907379224279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G002082F02LogY ^ 2) = (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogY) := pow_two q11EdgeS005G002082F02LogY
  have hBridge38 : (q11EdgeS005G002082F02LogY ^ 2) = N3.frac (4452754916374575413409) (5133633129907379224279201) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5133633129907379224279201 - (4452754916374575413409 : Int) * 1) * (5133633129907379224279201 : Int) = (5129180374991004648865792 : Int) * 1 * 5133633129907379224279201 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G002082F02LogY ^ 2)) = N3.frac (5129180374991004648865792) (5133633129907379224279201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (41472611991602138961996409084405198660572844982675336490430623499145874233625435347224216186750505615998912515508780419761414016997392301214873591229654505026449 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5133633129907379224279201 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (41436639928101015079350201757052977418907659621823788482893198827220446789968716234559190180459613788289839704734008995083954068063308085505676225107046336299008 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5129180374991004648865792 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (520100351042166522023484932941979050102948953708532176761072480102562201401252268799403324949442269991424120919674514395052469665597681496977 : Int) * 5133633129907379224279201 * (41436639928101015079350201757052977418907659621823788482893198827220446789968716234559190180459613788289839704734008995083954068063308085505676225107046336299008 : Int) = (520100351042166522023484932941979050102948953708532176761072480102562201401252268799403324949442269991424120919674514395052469665597681496977 : Int) * 41472611991602138961996409084405198660572844982675336490430623499145874233625435347224216186750505615998912515508780419761414016997392301214873591229654505026449 * (5129180374991004648865792 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogP6) / ((1 : Rat) - (q11EdgeS005G002082F02LogY ^ 2))) = N3.frac (520100351042166522023484932941979050102948953708532176761072480102562201401252268799403324949442269991424120919674514395052469665597681496977) (41436639928101015079350201757052977418907659621823788482893198827220446789968716234559190180459613788289839704734008995083954068063308085505676225107046336299008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (41436639928101015079350201757052977418907659621823788482893198827220446789968716234559190180459613788289839704734008995083954068063308085505676225107046336299008 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (20718319964050507539675100878526488709453829810911894241446599413610223394984358117279595090229806894144919852367004497541977034031654042752838112553523168149504 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (520100351042166522023484932941979050102948953708532176761072480102562201401252268799403324949442269991424120919674514395052469665597681496977 : Int) * (20718319964050507539675100878526488709453829810911894241446599413610223394984358117279595090229806894144919852367004497541977034031654042752838112553523168149504 : Int) = (520100351042166522023484932941979050102948953708532176761072480102562201401252268799403324949442269991424120919674514395052469665597681496977 : Int) * 1 * 41436639928101015079350201757052977418907659621823788482893198827220446789968716234559190180459613788289839704734008995083954068063308085505676225107046336299008 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogP6) / ((1 : Rat) - (q11EdgeS005G002082F02LogY ^ 2)))) = N3.frac (520100351042166522023484932941979050102948953708532176761072480102562201401252268799403324949442269991424120919674514395052469665597681496977) (20718319964050507539675100878526488709453829810911894241446599413610223394984358117279595090229806894144919852367004497541977034031654042752838112553523168149504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS005G002082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G002082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G002082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G002082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((583120296937 : Int) * 1099511627776 - (1166240593873 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G002082F02LogUp - q11EdgeS005G002082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1166240593873 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1166240593873 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1166240593873 : Int) = (1 : Int) * 1099511627776 * (1166240593873 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G002082F02LogUp - q11EdgeS005G002082F02LogDown) / q11EdgeS005G002082F02LogDown) = N3.frac (1) (1166240593873) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (444323464847841829884513538688041635324593763426171530999667445075291116435422341018556716845924439746534814905944256957997781226430410695 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (20718319964050507539675100878526488709453829810911894241446599413610223394984358117279595090229806894144919852367004497541977034031654042752838112553523168149504 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((26179228145618009921869939343615547713457231436396249008282854723984818226964002923938558193465916347978828972245587168428617080494550184 : Int) * 20718319964050507539675100878526488709453829810911894241446599413610223394984358117279595090229806894144919852367004497541977034031654042752838112553523168149504 - (520100351042166522023484932941979050102948953708532176761072480102562201401252268799403324949442269991424120919674514395052469665597681496977 : Int) * 444323464847841829884513538688041635324593763426171530999667445075291116435422341018556716845924439746534814905944256957997781226430410695) * (1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720 : Int) = (67138991618458023665503581303469563448909379990805627488893479719885829015770104946103567441156421628855108446684727138597684011504999111492777881576523930119129 : Int) * 444323464847841829884513538688041635324593763426171530999667445075291116435422341018556716845924439746534814905944256957997781226430410695 * 20718319964050507539675100878526488709453829810911894241446599413610223394984358117279595090229806894144919852367004497541977034031654042752838112553523168149504 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogP6) / ((1 : Rat) - (q11EdgeS005G002082F02LogY ^ 2))))) = N3.frac (67138991618458023665503581303469563448909379990805627488893479719885829015770104946103567441156421628855108446684727138597684011504999111492777881576523930119129) (1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G002082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (108671912958410064190114073593040168668743194541945856407123848700386265442289323468244336124671876828953799427050137268525003134893510089054689044041039872000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((67138991618458023665503581303469563448909379990805627488893479719885829015770104946103567441156421628855108446684727138597684011504999111492777881576523930119129 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720) * (108671912958410064190114073593040168668743194541945856407123848700386265442289323468244336124671876828953799427050137268525003134893510089054689044041039872000000000000000000000 : Int) = (307705393486304675217614028219438823385528718901465264372911510457878177314619024755022697056096386349422832496700292226274865849247756385185331148679162840889009384114062314121 : Int) * 1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720 * 250000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogP6) / ((1 : Rat) - (q11EdgeS005G002082F02LogY ^ 2))))) + ((q11EdgeS005G002082F02LogK : Rat) * L2.lo)) = N3.frac (307705393486304675217614028219438823385528718901465264372911510457878177314619024755022697056096386349422832496700292226274865849247756385185331148679162840889009384114062314121) (108671912958410064190114073593040168668743194541945856407123848700386265442289323468244336124671876828953799427050137268525003134893510089054689044041039872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (444323464847841829884513538688041635324593763426171530999667445075291116435422341018556716845924439746534814905944256957997781226430410695 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (20718319964050507539675100878526488709453829810911894241446599413610223394984358117279595090229806894144919852367004497541977034031654042752838112553523168149504 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((26179228145618009921869939343615547713457231436396249008282854723984818226964002923938558193465916347978828972245587168428617080494550184 : Int) * 20718319964050507539675100878526488709453829810911894241446599413610223394984358117279595090229806894144919852367004497541977034031654042752838112553523168149504 + (520100351042166522023484932941979050102948953708532176761072480102562201401252268799403324949442269991424120919674514395052469665597681496977 : Int) * 444323464847841829884513538688041635324593763426171530999667445075291116435422341018556716845924439746534814905944256957997781226430410695) * (1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720 : Int) = (67138991618458023722714619918107880871492722614423323000217864627824368459488077757385409595294171196789474191123376837654337312669195694948549544792268894786599 : Int) * 444323464847841829884513538688041635324593763426171530999667445075291116435422341018556716845924439746534814905944256957997781226430410695 * 20718319964050507539675100878526488709453829810911894241446599413610223394984358117279595090229806894144919852367004497541977034031654042752838112553523168149504 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogP6) / ((1 : Rat) - (q11EdgeS005G002082F02LogY ^ 2))))) = N3.frac (67138991618458023722714619918107880871492722614423323000217864627824368459488077757385409595294171196789474191123376837654337312669195694948549544792268894786599) (1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1166240593873 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((67138991618458023722714619918107880871492722614423323000217864627824368459488077757385409595294171196789474191123376837654337312669195694948549544792268894786599 : Int) * 1166240593873 + (1 : Int) * 1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720) * (1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720 : Int) = (67138991619435101354902465691181688797526319834266133142119160057522837253586894578003376725212870935912355593797803492039716589281609603944687213786764193715239 : Int) * 1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720 * 1166240593873 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogP6) / ((1 : Rat) - (q11EdgeS005G002082F02LogY ^ 2))))) + ((q11EdgeS005G002082F02LogUp - q11EdgeS005G002082F02LogDown) / q11EdgeS005G002082F02LogDown)) = N3.frac (67138991619435101354902465691181688797526319834266133142119160057522837253586894578003376725212870935912355593797803492039716589281609603944687213786764193715239) (1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G002082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (108671912958410064190114073593040168668743194541945856407123848700386265442289323468244336124671876828953799427050137268525003134893510089054689044041039872000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((67138991619435101354902465691181688797526319834266133142119160057522837253586894578003376725212870935912355593797803492039716589281609603944687213786764193715239 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720) * (108671912958410064190114073593040168668743194541945856407123848700386265442289323468244336124671876828953799427050137268525003134893510089054689044041039872000000000000000000000 : Int) = (307705393486397856607800043804365737315214832453247522708912479667171316292712652828037343436611771795290252508884781845544610240240622088950355742003557463024337141449894442359 : Int) * 1139507598022777914682130548318956879019960639600154183279562967748562286724139696450377729962639379177970591880185247364808736871740972351406096190443774248222720 * 125000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogP6) / ((1 : Rat) - (q11EdgeS005G002082F02LogY ^ 2))))) + ((q11EdgeS005G002082F02LogUp - q11EdgeS005G002082F02LogDown) / q11EdgeS005G002082F02LogDown)) + ((q11EdgeS005G002082F02LogK : Rat) * L2.hi)) = N3.frac (307705393486397856607800043804365737315214832453247522708912479667171316292712652828037343436611771795290252508884781845544610240240622088950355742003557463024337141449894442359) (108671912958410064190114073593040168668743194541945856407123848700386265442289323468244336124671876828953799427050137268525003134893510089054689044041039872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (108671912958410064190114073593040168668743194541945856407123848700386265442289323468244336124671876828953799427050137268525003134893510089054689044041039872000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3113275996135 : Int) * 108671912958410064190114073593040168668743194541945856407123848700386265442289323468244336124671876828953799427050137268525003134893510089054689044041039872000000000000000000000 ≤ (307705393486304675217614028219438823385528718901465264372911510457878177314619024755022697056096386349422832496700292226274865849247756385185331148679162840889009384114062314121 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (307705393486304675217614028219438823385528718901465264372911510457878177314619024755022697056096386349422832496700292226274865849247756385185331148679162840889009384114062314121 : Int) * 1099511627776 < ((3113275996135 : Int)+1) * 108671912958410064190114073593040168668743194541945856407123848700386265442289323468244336124671876828953799427050137268525003134893510089054689044041039872000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogP6) / ((1 : Rat) - (q11EdgeS005G002082F02LogY ^ 2))))) + ((q11EdgeS005G002082F02LogK : Rat) * L2.lo))) = N3.frac (3113275996135) 1099511627776 := root129_rdn_cert (3113275996135 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (108671912958410064190114073593040168668743194541945856407123848700386265442289323468244336124671876828953799427050137268525003134893510089054689044041039872000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3113275996137 : Int)-1) * 108671912958410064190114073593040168668743194541945856407123848700386265442289323468244336124671876828953799427050137268525003134893510089054689044041039872000000000000000000000 < (307705393486397856607800043804365737315214832453247522708912479667171316292712652828037343436611771795290252508884781845544610240240622088950355742003557463024337141449894442359 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (307705393486397856607800043804365737315214832453247522708912479667171316292712652828037343436611771795290252508884781845544610240240622088950355742003557463024337141449894442359 : Int) * 1099511627776 ≤ (3113275996137 : Int) * 108671912958410064190114073593040168668743194541945856407123848700386265442289323468244336124671876828953799427050137268525003134893510089054689044041039872000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogP6) / ((1 : Rat) - (q11EdgeS005G002082F02LogY ^ 2))))) + ((q11EdgeS005G002082F02LogUp - q11EdgeS005G002082F02LogDown) / q11EdgeS005G002082F02LogDown)) + ((q11EdgeS005G002082F02LogK : Rat) * L2.hi))) = N3.frac (3113275996137) 1099511627776 := root129_rup_cert (3113275996137 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G002082F02LogPositive.lo = N3.frac (3113275996135) (1099511627776) := by simp only [q11EdgeS005G002082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G002082F02LogPositive.hi = N3.frac (3113275996137) (1099511627776) := by simp only [q11EdgeS005G002082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3113275996135 : Int) * 1099511627776 = (3113275996135 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogP6) / ((1 : Rat) - (q11EdgeS005G002082F02LogY ^ 2))))) + ((q11EdgeS005G002082F02LogK : Rat) * L2.lo))) = q11EdgeS005G002082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3113275996137 : Int) * 1099511627776 = (3113275996137 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F02LogY * q11EdgeS005G002082F02LogP6) / ((1 : Rat) - (q11EdgeS005G002082F02LogY ^ 2))))) + ((q11EdgeS005G002082F02LogUp - q11EdgeS005G002082F02LogDown) / q11EdgeS005G002082F02LogDown)) + ((q11EdgeS005G002082F02LogK : Rat) * L2.hi))) = q11EdgeS005G002082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G002082F02LogValue : QI := ⟨((3113275996135 : Rat) / 1099511627776), ((3113275996137 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G002082F02LogValue_exact : logI q11EdgeS005G002082F02LogArgument = q11EdgeS005G002082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G002082F02LogArgument q11EdgeS005G002082F02LogK q11EdgeS005G002082F02LogPositive q11EdgeS005G002082F02LogValue q11EdgeS005G002082F02LogK_exact q11EdgeS005G002082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F02LogArgument = N3.frac (4131540894167853385819368544275594739024441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (243446618006775326481245492220636025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 243446618006775326481245492220636025000000 < (4131540894167853385819368544275594739024441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G002082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082F02LogPositive.lo = N3.frac (3113275996135) (1099511627776) := by simp only [q11EdgeS005G002082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G002082F02LogPositive.hi = N3.frac (3113275996137) (1099511627776) := by simp only [q11EdgeS005G002082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G002082F02LogValue.lo = N3.frac (3113275996135) (1099511627776) := by simp only [q11EdgeS005G002082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G002082F02LogValue.hi = N3.frac (3113275996137) (1099511627776) := by simp only [q11EdgeS005G002082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3113275996135 : Int) * 1099511627776 = (3113275996135 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082F02LogPositive.lo = q11EdgeS005G002082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3113275996137 : Int) * 1099511627776 = (3113275996137 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G002082F02LogPositive.hi = q11EdgeS005G002082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G002082F02AtanMagnitude : Rat := ((1958336101801535334229 : Rat) / 544481961637500000000)
def q11EdgeS005G002082F02AtanReduced : Rat := ((544481961637500000000 : Rat) / 1958336101801535334229)
def q11EdgeS005G002082F02AtanRatio : Rat := ((12917161455792039163 : Rat) / 492813315814331843348)
def q11EdgeS005G002082F02AtanDown : Rat := ((225151327 : Rat) / 8589934592)
def q11EdgeS005G002082F02AtanUp : Rat := ((28819369857 : Rat) / 1099511627776)
def q11EdgeS005G002082F02AtanIndex : Nat := 1
theorem q11EdgeS005G002082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G002082F02AtanArgument = q11EdgeS005G002082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G002082F02AtanArgument = N3.frac (1958336101801535334229) (544481961637500000000) := by simp only [q11EdgeS005G002082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 544481961637500000000 ≤ (1958336101801535334229 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G002082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082F02AtanMagnitude = N3.frac (1958336101801535334229) (544481961637500000000) := by simp only [q11EdgeS005G002082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1958336101801535334229 : Int) * 544481961637500000000 = (1958336101801535334229 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082F02AtanArgument = q11EdgeS005G002082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G002082F02AtanMagnitude = q11EdgeS005G002082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G002082F02AtanMagnitude = N3.frac (1958336101801535334229) (544481961637500000000) := by simp only [q11EdgeS005G002082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 544481961637500000000 < (1958336101801535334229 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G002082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1958336101801535334229 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1958336101801535334229 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 544481961637500000000 * (1958336101801535334229 : Int) = (544481961637500000000 : Int) * 1 * (1958336101801535334229 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G002082F02AtanMagnitude) = N3.frac (544481961637500000000) (1958336101801535334229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G002082F02AtanReduced = N3.frac (544481961637500000000) (1958336101801535334229) := by simp only [q11EdgeS005G002082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1958336101801535334229 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1958336101801535334229 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (544481961637500000000 : Int) * 1958336101801535334229 = (544481961637500000000 : Int) * 1958336101801535334229 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G002082F02AtanMagnitude) = q11EdgeS005G002082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G002082F02AtanIndex_exact : atIdx q11EdgeS005G002082F02AtanReduced = q11EdgeS005G002082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G002082F02AtanReduced = N3.frac (544481961637500000000) (1958336101801535334229) := by simp only [q11EdgeS005G002082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1958336101801535334229 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1958336101801535334229 ≤ (544481961637500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1958336101801535334229 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (544481961637500000000 : Int) * 8 < (3 : Int) * 1958336101801535334229 := by decide +kernel
  have hBridge25 : q11EdgeS005G002082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G002082F02AtanIndex]
theorem q11EdgeS005G002082F02AtanRatio_exact : (q11EdgeS005G002082F02AtanReduced - (q11EdgeS005G002082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G002082F02AtanReduced * ((q11EdgeS005G002082F02AtanIndex : Rat) / 4)) = q11EdgeS005G002082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G002082F02AtanReduced = N3.frac (544481961637500000000) (1958336101801535334229) := by simp only [q11EdgeS005G002082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G002082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G002082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G002082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G002082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1958336101801535334229 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7833344407206141336916 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((544481961637500000000 : Int) * 4 - (1 : Int) * 1958336101801535334229) * (7833344407206141336916 : Int) = (219591744748464665771 : Int) * 1958336101801535334229 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G002082F02AtanReduced - ((q11EdgeS005G002082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (219591744748464665771) (7833344407206141336916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1958336101801535334229 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1958336101801535334229 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (544481961637500000000 : Int) * (1 : Int) * (1958336101801535334229 : Int) = (136120490409375000000 : Int) * 1958336101801535334229 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082F02AtanReduced * ((q11EdgeS005G002082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (136120490409375000000) (1958336101801535334229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1958336101801535334229 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1958336101801535334229 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1958336101801535334229 + (136120490409375000000 : Int) * 1) * (1958336101801535334229 : Int) = (2094456592210910334229 : Int) * 1 * 1958336101801535334229 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G002082F02AtanReduced * ((q11EdgeS005G002082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2094456592210910334229) (1958336101801535334229) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7833344407206141336916 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1958336101801535334229 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (492813315814331843348 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2094456592210910334229 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (219591744748464665771 : Int) * 1958336101801535334229 * (492813315814331843348 : Int) = (12917161455792039163 : Int) * 7833344407206141336916 * (2094456592210910334229 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G002082F02AtanReduced - ((q11EdgeS005G002082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082F02AtanReduced * ((q11EdgeS005G002082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12917161455792039163) (492813315814331843348) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G002082F02AtanRatio = N3.frac (12917161455792039163) (492813315814331843348) := by simp only [q11EdgeS005G002082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (492813315814331843348 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (492813315814331843348 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (12917161455792039163 : Int) * 492813315814331843348 = (12917161455792039163 : Int) * 492813315814331843348 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G002082F02AtanReduced - ((q11EdgeS005G002082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082F02AtanReduced * ((q11EdgeS005G002082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G002082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G002082F02AtanDown_exact : rdn q11EdgeS005G002082F02AtanRatio = q11EdgeS005G002082F02AtanDown := by
  have hBridge1 : q11EdgeS005G002082F02AtanRatio = N3.frac (12917161455792039163) (492813315814331843348) := by simp only [q11EdgeS005G002082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (492813315814331843348 : Nat) := by decide +kernel
  have hInt3 : (28819369856 : Int) * 492813315814331843348 ≤ (12917161455792039163 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (12917161455792039163 : Int) * 1099511627776 < ((28819369856 : Int)+1) * 492813315814331843348 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G002082F02AtanRatio) = N3.frac (28819369856) 1099511627776 := root129_rdn_cert (28819369856 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082F02AtanDown = N3.frac (225151327) (8589934592) := by simp only [q11EdgeS005G002082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (28819369856 : Int) * 8589934592 = (225151327 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G002082F02AtanRatio) = q11EdgeS005G002082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G002082F02AtanUp_exact : rup q11EdgeS005G002082F02AtanRatio = q11EdgeS005G002082F02AtanUp := by
  have hBridge1 : q11EdgeS005G002082F02AtanRatio = N3.frac (12917161455792039163) (492813315814331843348) := by simp only [q11EdgeS005G002082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (492813315814331843348 : Nat) := by decide +kernel
  have hInt3 : ((28819369857 : Int)-1) * 492813315814331843348 < (12917161455792039163 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (12917161455792039163 : Int) * 1099511627776 ≤ (28819369857 : Int) * 492813315814331843348 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G002082F02AtanRatio) = N3.frac (28819369857) 1099511627776 := root129_rup_cert (28819369857 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082F02AtanUp = N3.frac (28819369857) (1099511627776) := by simp only [q11EdgeS005G002082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (28819369857 : Int) * 1099511627776 = (28819369857 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G002082F02AtanRatio) = q11EdgeS005G002082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G002082F02AtanH0 : Rat := ((7577088875578522706456995763800965862560505218946346574441661515332784264748672305130660355924559314437 : Rat) / (3465 * 2 ^ 330))
def q11EdgeS005G002082F02AtanH1 : Rat := ((34223298800847255447477350336310666891285184554146528519598698276821226902038448187 : Rat) / (3465 * 2 ^ 264))
def q11EdgeS005G002082F02AtanH2 : Rat := ((278265469328434323134614117087203368725416344732670838330032517 : Rat) / (3465 * 2 ^ 198))
def q11EdgeS005G002082F02AtanH3 : Rat := ((538719413212036864037487733196429872688575 : Rat) / (693 * 2 ^ 132))
def q11EdgeS005G002082F02AtanH4 : Rat := ((811200501162771522743 : Rat) / (99 * 2 ^ 66))
def q11EdgeS005G002082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082F02AtanP1 : Rat := ((50693120049860929 : Rat) / (1 * 2 ^ 66))
def q11EdgeS005G002082F02AtanP2 : Rat := ((2569792420389612116703072240743041 : Rat) / (1 * 2 ^ 132))
def q11EdgeS005G002082F02AtanP3 : Rat := ((130270795670033291203267447557127465655479674545089 : Rat) / (1 * 2 ^ 198))
def q11EdgeS005G002082F02AtanP4 : Rat := ((6603833083891900928639218471429612242426265808272952601115789927681 : Rat) / (1 * 2 ^ 264))
def q11EdgeS005G002082F02AtanP5 : Rat := ((334768903310975453327404454556312043778224208287824606164100174963323977083017475649 : Rat) / (1 * 2 ^ 330))
def q11EdgeS005G002082F02AtanP6 : Rat := ((16970480204503564491976925302458200455610774494310616294749904113837939141880529280505796339094017921 : Rat) / (1 * 2 ^ 396))
theorem q11EdgeS005G002082F02AtanH6_exact : hsum (-q11EdgeS005G002082F02AtanDown ^ 2) 6 0 = q11EdgeS005G002082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G002082F02AtanDown = N3.frac (225151327) (8589934592) := by simp only [q11EdgeS005G002082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (225151327 : Int) * (225151327 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (50693120049860929 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F02AtanDown ^ 2) = (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) := pow_two q11EdgeS005G002082F02AtanDown
  have hBridge8 : (q11EdgeS005G002082F02AtanDown ^ 2) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F02AtanDown ^ 2)) = N3.frac (-50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G002082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G002082F02AtanH5_exact : hsum (-q11EdgeS005G002082F02AtanDown ^ 2) 5 1 = q11EdgeS005G002082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G002082F02AtanDown = N3.frac (225151327) (8589934592) := by simp only [q11EdgeS005G002082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (225151327 : Int) * (225151327 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (50693120049860929 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F02AtanDown ^ 2) = (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) := pow_two q11EdgeS005G002082F02AtanDown
  have hBridge8 : (q11EdgeS005G002082F02AtanDown ^ 2) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F02AtanDown ^ 2)) = N3.frac (-50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-50693120049860929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH6)) = q11EdgeS005G002082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F02AtanDown ^ 2) 5 0 q11EdgeS005G002082F02AtanH6 q11EdgeS005G002082F02AtanH5 q11EdgeS005G002082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ae9dfa175a279d47 : q11EdgeS005G002082F02AtanH4 = N3.frac (811200501162771522743) (((99 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F02AtanH4_exact : hsum (-q11EdgeS005G002082F02AtanDown ^ 2) 4 2 = q11EdgeS005G002082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G002082F02AtanDown = N3.frac (225151327) (8589934592) := by simp only [q11EdgeS005G002082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (225151327 : Int) * (225151327 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (50693120049860929 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F02AtanDown ^ 2) = (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) := pow_two q11EdgeS005G002082F02AtanDown
  have hBridge8 : (q11EdgeS005G002082F02AtanDown ^ 2) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F02AtanDown ^ 2)) = N3.frac (-50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F02AtanH4 = N3.frac (811200501162771522743) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_ae9dfa175a279d47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-50693120049860929 : Int) * (1 : Int) * (((11 * 2 ^ 66 : Nat) : Int) : Int) = (-50693120049860929 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH5) = N3.frac (-50693120049860929) (((11 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 66 : Nat) : Int) + (-50693120049860929 : Int) * 9) * (((99 * 2 ^ 66 : Nat) : Int) : Int) = (811200501162771522743 : Int) * 9 * ((11 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH5)) = N3.frac (811200501162771522743) (((99 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (811200501162771522743 : Int) * ((99 * 2 ^ 66 : Nat) : Int) = (811200501162771522743 : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH5)) = q11EdgeS005G002082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F02AtanDown ^ 2) 4 1 q11EdgeS005G002082F02AtanH5 q11EdgeS005G002082F02AtanH4 q11EdgeS005G002082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a04ff22e3dac4986 : q11EdgeS005G002082F02AtanH3 = N3.frac (538719413212036864037487733196429872688575) (((693 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F02AtanH3_exact : hsum (-q11EdgeS005G002082F02AtanDown ^ 2) 3 3 = q11EdgeS005G002082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G002082F02AtanDown = N3.frac (225151327) (8589934592) := by simp only [q11EdgeS005G002082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (225151327 : Int) * (225151327 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (50693120049860929 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F02AtanDown ^ 2) = (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) := pow_two q11EdgeS005G002082F02AtanDown
  have hBridge8 : (q11EdgeS005G002082F02AtanDown ^ 2) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F02AtanDown ^ 2)) = N3.frac (-50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F02AtanH3 = N3.frac (538719413212036864037487733196429872688575) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_a04ff22e3dac4986
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F02AtanH4 = N3.frac (811200501162771522743) (((99 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_ae9dfa175a279d47
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-50693120049860929 : Int) * (811200501162771522743 : Int) * (((99 * 2 ^ 132 : Nat) : Int) : Int) = (-41122284389951726928234996498710608247 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((99 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH4) = N3.frac (-41122284389951726928234996498710608247) (((99 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 132 : Nat) : Int) + (-41122284389951726928234996498710608247 : Int) * 7) * (((693 * 2 ^ 132 : Nat) : Int) : Int) = (538719413212036864037487733196429872688575 : Int) * 7 * ((99 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH4)) = N3.frac (538719413212036864037487733196429872688575) (((693 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (538719413212036864037487733196429872688575 : Int) * ((693 * 2 ^ 132 : Nat) : Int) = (538719413212036864037487733196429872688575 : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH4)) = q11EdgeS005G002082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F02AtanDown ^ 2) 3 2 q11EdgeS005G002082F02AtanH4 q11EdgeS005G002082F02AtanH3 q11EdgeS005G002082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2d85b7ace2cdafe7 : q11EdgeS005G002082F02AtanH2 = N3.frac (278265469328434323134614117087203368725416344732670838330032517) (((3465 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F02AtanH2_exact : hsum (-q11EdgeS005G002082F02AtanDown ^ 2) 2 4 = q11EdgeS005G002082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G002082F02AtanDown = N3.frac (225151327) (8589934592) := by simp only [q11EdgeS005G002082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (225151327 : Int) * (225151327 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (50693120049860929 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F02AtanDown ^ 2) = (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) := pow_two q11EdgeS005G002082F02AtanDown
  have hBridge8 : (q11EdgeS005G002082F02AtanDown ^ 2) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F02AtanDown ^ 2)) = N3.frac (-50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F02AtanH2 = N3.frac (278265469328434323134614117087203368725416344732670838330032517) (((3465 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_2d85b7ace2cdafe7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F02AtanH3 = N3.frac (538719413212036864037487733196429872688575) (((693 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_a04ff22e3dac4986
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-50693120049860929 : Int) * (538719413212036864037487733196429872688575 : Int) * (((693 * 2 ^ 198 : Nat) : Int) : Int) = (-27309367887148420606163082180610432311064788039604077186175 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((693 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH3) = N3.frac (-27309367887148420606163082180610432311064788039604077186175) (((693 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 198 : Nat) : Int) + (-27309367887148420606163082180610432311064788039604077186175 : Int) * 5) * (((3465 * 2 ^ 198 : Nat) : Int) : Int) = (278265469328434323134614117087203368725416344732670838330032517 : Int) * 5 * ((693 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH3)) = N3.frac (278265469328434323134614117087203368725416344732670838330032517) (((3465 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (278265469328434323134614117087203368725416344732670838330032517 : Int) * ((3465 * 2 ^ 198 : Nat) : Int) = (278265469328434323134614117087203368725416344732670838330032517 : Int) * ((3465 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH3)) = q11EdgeS005G002082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F02AtanDown ^ 2) 2 3 q11EdgeS005G002082F02AtanH3 q11EdgeS005G002082F02AtanH2 q11EdgeS005G002082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_63dc8e95e99f79c4 : q11EdgeS005G002082F02AtanH1 = N3.frac (34223298800847255447477350336310666891285184554146528519598698276821226902038448187) (((3465 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F02AtanH1_exact : hsum (-q11EdgeS005G002082F02AtanDown ^ 2) 1 5 = q11EdgeS005G002082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G002082F02AtanDown = N3.frac (225151327) (8589934592) := by simp only [q11EdgeS005G002082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (225151327 : Int) * (225151327 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (50693120049860929 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F02AtanDown ^ 2) = (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) := pow_two q11EdgeS005G002082F02AtanDown
  have hBridge8 : (q11EdgeS005G002082F02AtanDown ^ 2) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F02AtanDown ^ 2)) = N3.frac (-50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F02AtanH1 = N3.frac (34223298800847255447477350336310666891285184554146528519598698276821226902038448187) (((3465 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_63dc8e95e99f79c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F02AtanH2 = N3.frac (278265469328434323134614117087203368725416344732670838330032517) (((3465 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_2d85b7ace2cdafe7
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-50693120049860929 : Int) * (278265469328434323134614117087203368725416344732670838330032517 : Int) * (((3465 * 2 ^ 264 : Nat) : Int) : Int) = (-14106144842397215364118511058173702769684511790073455588120162638527269897828293 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((3465 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH2) = N3.frac (-14106144842397215364118511058173702769684511790073455588120162638527269897828293) (((3465 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) + (-14106144842397215364118511058173702769684511790073455588120162638527269897828293 : Int) * 3) * (((3465 * 2 ^ 264 : Nat) : Int) : Int) = (34223298800847255447477350336310666891285184554146528519598698276821226902038448187 : Int) * 3 * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH2)) = N3.frac (34223298800847255447477350336310666891285184554146528519598698276821226902038448187) (((3465 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (34223298800847255447477350336310666891285184554146528519598698276821226902038448187 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) = (34223298800847255447477350336310666891285184554146528519598698276821226902038448187 : Int) * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH2)) = q11EdgeS005G002082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F02AtanDown ^ 2) 1 4 q11EdgeS005G002082F02AtanH2 q11EdgeS005G002082F02AtanH1 q11EdgeS005G002082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b6ef823ac9784f8d : q11EdgeS005G002082F02AtanH0 = N3.frac (7577088875578522706456995763800965862560505218946346574441661515332784264748672305130660355924559314437) (((3465 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F02AtanH0_exact : hsum (-q11EdgeS005G002082F02AtanDown ^ 2) 0 6 = q11EdgeS005G002082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G002082F02AtanDown = N3.frac (225151327) (8589934592) := by simp only [q11EdgeS005G002082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (225151327 : Int) * (225151327 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (50693120049860929 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge6 : (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F02AtanDown ^ 2) = (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) := pow_two q11EdgeS005G002082F02AtanDown
  have hBridge8 : (q11EdgeS005G002082F02AtanDown ^ 2) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F02AtanDown ^ 2)) = N3.frac (-50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F02AtanH0 = N3.frac (7577088875578522706456995763800965862560505218946346574441661515332784264748672305130660355924559314437) (((3465 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_b6ef823ac9784f8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F02AtanH1 = N3.frac (34223298800847255447477350336310666891285184554146528519598698276821226902038448187) (((3465 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_63dc8e95e99f79c4
  have hInt20 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-50693120049860929 : Int) * (34223298800847255447477350336310666891285184554146528519598698276821226902038448187 : Int) * (((3465 * 2 ^ 330 : Nat) : Int) : Int) = (-1734885794613611493724453161592168388226859098634517773633635877702877477165268838812802460322185723 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((3465 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH1) = N3.frac (-1734885794613611493724453161592168388226859098634517773633635877702877477165268838812802460322185723) (((3465 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) + (-1734885794613611493724453161592168388226859098634517773633635877702877477165268838812802460322185723 : Int) * 1) * (((3465 * 2 ^ 330 : Nat) : Int) : Int) = (7577088875578522706456995763800965862560505218946346574441661515332784264748672305130660355924559314437 : Int) * 1 * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH1)) = N3.frac (7577088875578522706456995763800965862560505218946346574441661515332784264748672305130660355924559314437) (((3465 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7577088875578522706456995763800965862560505218946346574441661515332784264748672305130660355924559314437 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) = (7577088875578522706456995763800965862560505218946346574441661515332784264748672305130660355924559314437 : Int) * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082F02AtanDown ^ 2)) * q11EdgeS005G002082F02AtanH1)) = q11EdgeS005G002082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F02AtanDown ^ 2) 0 5 q11EdgeS005G002082F02AtanH1 q11EdgeS005G002082F02AtanH0 q11EdgeS005G002082F02AtanH1_exact hBridge33
theorem q11EdgeS005G002082F02AtanP0_exact : (q11EdgeS005G002082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G002082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G002082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_de416608a58b47f1 : q11EdgeS005G002082F02AtanP1 = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F02AtanP1_exact : (q11EdgeS005G002082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G002082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G002082F02AtanP1 = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_de416608a58b47f1
  have hBridge2 : q11EdgeS005G002082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F02AtanDown = N3.frac (225151327) (8589934592) := by simp only [q11EdgeS005G002082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (225151327 : Int) * (225151327 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (50693120049860929 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F02AtanDown ^ 2) = (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) := pow_two q11EdgeS005G002082F02AtanDown
  have hBridge10 : (q11EdgeS005G002082F02AtanDown ^ 2) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (50693120049860929 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (50693120049860929 : Int) * 1 * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F02AtanP0 * (q11EdgeS005G002082F02AtanDown ^ 2)) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50693120049860929 : Int) * ((1 * 2 ^ 66 : Nat) : Int) = (50693120049860929 : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F02AtanP0 * (q11EdgeS005G002082F02AtanDown ^ 2)) = q11EdgeS005G002082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F02AtanDown ^ 2) 0 q11EdgeS005G002082F02AtanP0 q11EdgeS005G002082F02AtanP1 q11EdgeS005G002082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_55f9f87a50805e09 : q11EdgeS005G002082F02AtanP2 = N3.frac (2569792420389612116703072240743041) (((1 * 2 ^ 132 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F02AtanP2_exact : (q11EdgeS005G002082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G002082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G002082F02AtanP2 = N3.frac (2569792420389612116703072240743041) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_55f9f87a50805e09
  have hBridge2 : q11EdgeS005G002082F02AtanP1 = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := root158SharedFracBridge_de416608a58b47f1
  have hBridge3 : q11EdgeS005G002082F02AtanDown = N3.frac (225151327) (8589934592) := by simp only [q11EdgeS005G002082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (225151327 : Int) * (225151327 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (50693120049860929 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F02AtanDown ^ 2) = (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) := pow_two q11EdgeS005G002082F02AtanDown
  have hBridge10 : (q11EdgeS005G002082F02AtanDown ^ 2) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50693120049860929 : Int) * (50693120049860929 : Int) * (((1 * 2 ^ 132 : Nat) : Int) : Int) = (2569792420389612116703072240743041 : Int) * ((1 * 2 ^ 66 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F02AtanP1 * (q11EdgeS005G002082F02AtanDown ^ 2)) = N3.frac (2569792420389612116703072240743041) (((1 * 2 ^ 132 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2569792420389612116703072240743041 : Int) * ((1 * 2 ^ 132 : Nat) : Int) = (2569792420389612116703072240743041 : Int) * ((1 * 2 ^ 132 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F02AtanP1 * (q11EdgeS005G002082F02AtanDown ^ 2)) = q11EdgeS005G002082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F02AtanDown ^ 2) 1 q11EdgeS005G002082F02AtanP1 q11EdgeS005G002082F02AtanP2 q11EdgeS005G002082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4d306d059c26f263 : q11EdgeS005G002082F02AtanP3 = N3.frac (130270795670033291203267447557127465655479674545089) (((1 * 2 ^ 198 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F02AtanP3_exact : (q11EdgeS005G002082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G002082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G002082F02AtanP3 = N3.frac (130270795670033291203267447557127465655479674545089) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_4d306d059c26f263
  have hBridge2 : q11EdgeS005G002082F02AtanP2 = N3.frac (2569792420389612116703072240743041) (((1 * 2 ^ 132 : Nat) : Int)) := root158SharedFracBridge_55f9f87a50805e09
  have hBridge3 : q11EdgeS005G002082F02AtanDown = N3.frac (225151327) (8589934592) := by simp only [q11EdgeS005G002082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (225151327 : Int) * (225151327 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (50693120049860929 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F02AtanDown ^ 2) = (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) := pow_two q11EdgeS005G002082F02AtanDown
  have hBridge10 : (q11EdgeS005G002082F02AtanDown ^ 2) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 132 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 132 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2569792420389612116703072240743041 : Int) * (50693120049860929 : Int) * (((1 * 2 ^ 198 : Nat) : Int) : Int) = (130270795670033291203267447557127465655479674545089 : Int) * ((1 * 2 ^ 132 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F02AtanP2 * (q11EdgeS005G002082F02AtanDown ^ 2)) = N3.frac (130270795670033291203267447557127465655479674545089) (((1 * 2 ^ 198 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130270795670033291203267447557127465655479674545089 : Int) * ((1 * 2 ^ 198 : Nat) : Int) = (130270795670033291203267447557127465655479674545089 : Int) * ((1 * 2 ^ 198 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F02AtanP2 * (q11EdgeS005G002082F02AtanDown ^ 2)) = q11EdgeS005G002082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F02AtanDown ^ 2) 2 q11EdgeS005G002082F02AtanP2 q11EdgeS005G002082F02AtanP3 q11EdgeS005G002082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_12d68d3b0b28b570 : q11EdgeS005G002082F02AtanP4 = N3.frac (6603833083891900928639218471429612242426265808272952601115789927681) (((1 * 2 ^ 264 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F02AtanP4_exact : (q11EdgeS005G002082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G002082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G002082F02AtanP4 = N3.frac (6603833083891900928639218471429612242426265808272952601115789927681) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_12d68d3b0b28b570
  have hBridge2 : q11EdgeS005G002082F02AtanP3 = N3.frac (130270795670033291203267447557127465655479674545089) (((1 * 2 ^ 198 : Nat) : Int)) := root158SharedFracBridge_4d306d059c26f263
  have hBridge3 : q11EdgeS005G002082F02AtanDown = N3.frac (225151327) (8589934592) := by simp only [q11EdgeS005G002082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (225151327 : Int) * (225151327 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (50693120049860929 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F02AtanDown ^ 2) = (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) := pow_two q11EdgeS005G002082F02AtanDown
  have hBridge10 : (q11EdgeS005G002082F02AtanDown ^ 2) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 198 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 198 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130270795670033291203267447557127465655479674545089 : Int) * (50693120049860929 : Int) * (((1 * 2 ^ 264 : Nat) : Int) : Int) = (6603833083891900928639218471429612242426265808272952601115789927681 : Int) * ((1 * 2 ^ 198 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F02AtanP3 * (q11EdgeS005G002082F02AtanDown ^ 2)) = N3.frac (6603833083891900928639218471429612242426265808272952601115789927681) (((1 * 2 ^ 264 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6603833083891900928639218471429612242426265808272952601115789927681 : Int) * ((1 * 2 ^ 264 : Nat) : Int) = (6603833083891900928639218471429612242426265808272952601115789927681 : Int) * ((1 * 2 ^ 264 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F02AtanP3 * (q11EdgeS005G002082F02AtanDown ^ 2)) = q11EdgeS005G002082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F02AtanDown ^ 2) 3 q11EdgeS005G002082F02AtanP3 q11EdgeS005G002082F02AtanP4 q11EdgeS005G002082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_33c3e01679e01574 : q11EdgeS005G002082F02AtanP5 = N3.frac (334768903310975453327404454556312043778224208287824606164100174963323977083017475649) (((1 * 2 ^ 330 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F02AtanP5_exact : (q11EdgeS005G002082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G002082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G002082F02AtanP5 = N3.frac (334768903310975453327404454556312043778224208287824606164100174963323977083017475649) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_33c3e01679e01574
  have hBridge2 : q11EdgeS005G002082F02AtanP4 = N3.frac (6603833083891900928639218471429612242426265808272952601115789927681) (((1 * 2 ^ 264 : Nat) : Int)) := root158SharedFracBridge_12d68d3b0b28b570
  have hBridge3 : q11EdgeS005G002082F02AtanDown = N3.frac (225151327) (8589934592) := by simp only [q11EdgeS005G002082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (225151327 : Int) * (225151327 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (50693120049860929 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F02AtanDown ^ 2) = (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) := pow_two q11EdgeS005G002082F02AtanDown
  have hBridge10 : (q11EdgeS005G002082F02AtanDown ^ 2) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 264 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 264 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6603833083891900928639218471429612242426265808272952601115789927681 : Int) * (50693120049860929 : Int) * (((1 * 2 ^ 330 : Nat) : Int) : Int) = (334768903310975453327404454556312043778224208287824606164100174963323977083017475649 : Int) * ((1 * 2 ^ 264 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F02AtanP4 * (q11EdgeS005G002082F02AtanDown ^ 2)) = N3.frac (334768903310975453327404454556312043778224208287824606164100174963323977083017475649) (((1 * 2 ^ 330 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (334768903310975453327404454556312043778224208287824606164100174963323977083017475649 : Int) * ((1 * 2 ^ 330 : Nat) : Int) = (334768903310975453327404454556312043778224208287824606164100174963323977083017475649 : Int) * ((1 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F02AtanP4 * (q11EdgeS005G002082F02AtanDown ^ 2)) = q11EdgeS005G002082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F02AtanDown ^ 2) 4 q11EdgeS005G002082F02AtanP4 q11EdgeS005G002082F02AtanP5 q11EdgeS005G002082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c55264c1c74777b7 : q11EdgeS005G002082F02AtanP6 = N3.frac (16970480204503564491976925302458200455610774494310616294749904113837939141880529280505796339094017921) (((1 * 2 ^ 396 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F02AtanP6_exact : (q11EdgeS005G002082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G002082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G002082F02AtanP6 = N3.frac (16970480204503564491976925302458200455610774494310616294749904113837939141880529280505796339094017921) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_c55264c1c74777b7
  have hBridge2 : q11EdgeS005G002082F02AtanP5 = N3.frac (334768903310975453327404454556312043778224208287824606164100174963323977083017475649) (((1 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_33c3e01679e01574
  have hBridge3 : q11EdgeS005G002082F02AtanDown = N3.frac (225151327) (8589934592) := by simp only [q11EdgeS005G002082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (225151327 : Int) * (225151327 : Int) * (((1 * 2 ^ 66 : Nat) : Int) : Int) = (50693120049860929 : Int) * 8589934592 * 8589934592 := rfl
  have hBridge8 : (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F02AtanDown ^ 2) = (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanDown) := pow_two q11EdgeS005G002082F02AtanDown
  have hBridge10 : (q11EdgeS005G002082F02AtanDown ^ 2) = N3.frac (50693120049860929) (((1 * 2 ^ 66 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 66 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 66 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (334768903310975453327404454556312043778224208287824606164100174963323977083017475649 : Int) * (50693120049860929 : Int) * (((1 * 2 ^ 396 : Nat) : Int) : Int) = (16970480204503564491976925302458200455610774494310616294749904113837939141880529280505796339094017921 : Int) * ((1 * 2 ^ 330 : Nat) : Int) * ((1 * 2 ^ 66 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F02AtanP5 * (q11EdgeS005G002082F02AtanDown ^ 2)) = N3.frac (16970480204503564491976925302458200455610774494310616294749904113837939141880529280505796339094017921) (((1 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16970480204503564491976925302458200455610774494310616294749904113837939141880529280505796339094017921 : Int) * ((1 * 2 ^ 396 : Nat) : Int) = (16970480204503564491976925302458200455610774494310616294749904113837939141880529280505796339094017921 : Int) * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F02AtanP5 * (q11EdgeS005G002082F02AtanDown ^ 2)) = q11EdgeS005G002082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F02AtanDown ^ 2) 5 q11EdgeS005G002082F02AtanP5 q11EdgeS005G002082F02AtanP6 q11EdgeS005G002082F02AtanP5_exact hBridge19
def q11EdgeS005G002082F02AtanSeries : QI := ⟨((1636439517245572654726858151090892267983953785856033452053532166748294837030487896685296869612565738181659301715548513862921896275113 : Rat) / (45045 * 2 ^ 429)), ((1636439517302368282565068027342087245372583687644859988976218379570482324293132644702972670327208440261870484986018427294107026117463 : Rat) / (45045 * 2 ^ 429))⟩
def q11EdgeS005G002082F02AtanShifted : QI := ⟨((1615022002638733168108656551842388160832121203858224469829009117106601193377700100996906995555483173443084094665966476908548279122359165822761357913 : Rat) / (4295825958251953125 * 2 ^ 429)), ((1615022002644149621275914316908808437735115318611332660589047542636318747936568413901881114505826029685268431365779450000301486990945365000792911271 : Rat) / (4295825958251953125 * 2 ^ 429))⟩
def q11EdgeS005G002082F02AtanPositive : QI := ⟨((7739782044178163324752720343650973701846459977408759596685218188353956129507155142645652990232724116245817777692355357529829759722436606444276994649 : Rat) / (4295825958251953125 * 2 ^ 429)), ((7739782044183579777949755374831550726889243117212203958934327102827799731588700460533762718049306617060697762376425305627542713736689982797123759527 : Rat) / (4295825958251953125 * 2 ^ 429))⟩
def q11EdgeS005G002082F02AtanValue : QI := ⟨((357234791191 : Rat) / 274877906944), ((714469582383 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_be182179146118b8 : q11EdgeS005G002082F02AtanSeries.lo = N3.frac (1636439517245572654726858151090892267983953785856033452053532166748294837030487896685296869612565738181659301715548513862921896275113) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b7d5f16ac26803f : q11EdgeS005G002082F02AtanSeries.hi = N3.frac (1636439517302368282565068027342087245372583687644859988976218379570482324293132644702972670327208440261870484986018427294107026117463) (((45045 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F02AtanSeries_exact : atser q11EdgeS005G002082F02AtanRatio = q11EdgeS005G002082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G002082F02AtanRatio q11EdgeS005G002082F02AtanDown q11EdgeS005G002082F02AtanUp q11EdgeS005G002082F02AtanH0 q11EdgeS005G002082F02AtanP6 q11EdgeS005G002082F02AtanSeries
    q11EdgeS005G002082F02AtanDown_exact q11EdgeS005G002082F02AtanUp_exact q11EdgeS005G002082F02AtanH0_exact q11EdgeS005G002082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F02AtanDown = N3.frac (225151327) (8589934592) := by simp only [q11EdgeS005G002082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082F02AtanUp = N3.frac (28819369857) (1099511627776) := by simp only [q11EdgeS005G002082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082F02AtanH0 = N3.frac (7577088875578522706456995763800965862560505218946346574441661515332784264748672305130660355924559314437) (((3465 * 2 ^ 330 : Nat) : Int)) := root158SharedFracBridge_b6ef823ac9784f8d
  have hBridge7 : q11EdgeS005G002082F02AtanP6 = N3.frac (16970480204503564491976925302458200455610774494310616294749904113837939141880529280505796339094017921) (((1 * 2 ^ 396 : Nat) : Int)) := root158SharedFracBridge_c55264c1c74777b7
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (8589934592 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 8589934592 ≤ (225151327 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G002082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 330 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 330 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (225151327 : Int) * (7577088875578522706456995763800965862560505218946346574441661515332784264748672305130660355924559314437 : Int) * (((3465 * 2 ^ 363 : Nat) : Int) : Int) = (1705991615133442280058424064653166027837197367836195473037444374262007223812882890988317087522706841535700807899 : Int) * 8589934592 * ((3465 * 2 ^ 330 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanH0) = N3.frac (1705991615133442280058424064653166027837197367836195473037444374262007223812882890988317087522706841535700807899) (((3465 * 2 ^ 363 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (225151327 : Int) * (16970480204503564491976925302458200455610774494310616294749904113837939141880529280505796339094017921 : Int) * (((1 * 2 ^ 429 : Nat) : Int) : Int) = (3820926137871208921598685585228340194612770472891789208950764044353371060739642442968235276938760112674931167 : Int) * 8589934592 * ((1 * 2 ^ 396 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanP6) = N3.frac (3820926137871208921598685585228340194612770472891789208950764044353371060739642442968235276938760112674931167) (((1 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3820926137871208921598685585228340194612770472891789208950764044353371060739642442968235276938760112674931167 : Int) * 1 * (((13 * 2 ^ 429 : Nat) : Int) : Int) = (3820926137871208921598685585228340194612770472891789208950764044353371060739642442968235276938760112674931167 : Int) * ((1 * 2 ^ 429 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanP6) / (13 : Rat)) = N3.frac (3820926137871208921598685585228340194612770472891789208950764044353371060739642442968235276938760112674931167) (((13 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1705991615133442280058424064653166027837197367836195473037444374262007223812882890988317087522706841535700807899 : Int) * ((13 * 2 ^ 429 : Nat) : Int) - (3820926137871208921598685585228340194612770472891789208950764044353371060739642442968235276938760112674931167 : Int) * ((3465 * 2 ^ 363 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (1636439517245572654726858151090892267983953785856033452053532166748294837030487896685296869612565738181659301715548513862921896275113 : Int) * ((3465 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanH0) - ((q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanP6) / (13 : Rat))) = N3.frac (1636439517245572654726858151090892267983953785856033452053532166748294837030487896685296869612565738181659301715548513862921896275113) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 363 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 363 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1705991615133442280058424064653166027837197367836195473037444374262007223812882890988317087522706841535700807899 : Int) * ((13 * 2 ^ 429 : Nat) : Int) + (3820926137871208921598685585228340194612770472891789208950764044353371060739642442968235276938760112674931167 : Int) * ((3465 * 2 ^ 363 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (1636439517245572654753337169226339745810632676961665849602198666125434936248516691512665731063491460311429172184734121443759169262423 : Int) * ((3465 * 2 ^ 363 : Nat) : Int) * ((13 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanH0) + ((q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanP6) / (13 : Rat))) = N3.frac (1636439517245572654753337169226339745810632676961665849602198666125434936248516691512665731063491460311429172184734121443759169262423) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (8589934592 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((28819369857 : Int) * 8589934592 - (225151327 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := by decide +kernel
  have hBridge43 : (q11EdgeS005G002082F02AtanUp - q11EdgeS005G002082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1636439517245572654753337169226339745810632676961665849602198666125434936248516691512665731063491460311429172184734121443759169262423 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 429 : Nat) : Int) : Int) = (1636439517302368282565068027342087245372583687644859988976218379570482324293132644702972670327208440261870484986018427294107026117463 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanH0) + ((q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G002082F02AtanUp - q11EdgeS005G002082F02AtanDown)) = N3.frac (1636439517302368282565068027342087245372583687644859988976218379570482324293132644702972670327208440261870484986018427294107026117463) (((45045 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G002082F02AtanSeries.lo = N3.frac (1636439517245572654726858151090892267983953785856033452053532166748294837030487896685296869612565738181659301715548513862921896275113) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_be182179146118b8
  have hBridge52 : q11EdgeS005G002082F02AtanSeries.hi = N3.frac (1636439517302368282565068027342087245372583687644859988976218379570482324293132644702972670327208440261870484986018427294107026117463) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_2b7d5f16ac26803f
  have hInt53 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1636439517245572654726858151090892267983953785856033452053532166748294837030487896685296869612565738181659301715548513862921896275113 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (1636439517245572654726858151090892267983953785856033452053532166748294837030487896685296869612565738181659301715548513862921896275113 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanH0) - ((q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanP6) / (13 : Rat))) = q11EdgeS005G002082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1636439517302368282565068027342087245372583687644859988976218379570482324293132644702972670327208440261870484986018427294107026117463 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) = (1636439517302368282565068027342087245372583687644859988976218379570482324293132644702972670327208440261870484986018427294107026117463 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanH0) + ((q11EdgeS005G002082F02AtanDown * q11EdgeS005G002082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G002082F02AtanUp - q11EdgeS005G002082F02AtanDown)) = q11EdgeS005G002082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b88969e7454be7e4 : q11EdgeS005G002082F02AtanShifted.lo = N3.frac (1615022002638733168108656551842388160832121203858224469829009117106601193377700100996906995555483173443084094665966476908548279122359165822761357913) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22a8c1e73baa2bf8 : q11EdgeS005G002082F02AtanShifted.hi = N3.frac (1615022002644149621275914316908808437735115318611332660589047542636318747936568413901881114505826029685268431365779450000301486990945365000792911271) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F02AtanShifted_exact : atanS q11EdgeS005G002082F02AtanReduced = q11EdgeS005G002082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G002082F02AtanReduced q11EdgeS005G002082F02AtanRatio q11EdgeS005G002082F02AtanIndex q11EdgeS005G002082F02AtanSeries q11EdgeS005G002082F02AtanShifted
    q11EdgeS005G002082F02AtanIndex_exact q11EdgeS005G002082F02AtanRatio_exact q11EdgeS005G002082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082F02AtanSeries.lo = N3.frac (1636439517245572654726858151090892267983953785856033452053532166748294837030487896685296869612565738181659301715548513862921896275113) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_be182179146118b8
  have hBridge9 : q11EdgeS005G002082F02AtanSeries.hi = N3.frac (1636439517302368282565068027342087245372583687644859988976218379570482324293132644702972670327208440261870484986018427294107026117463) (((45045 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_2b7d5f16ac26803f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) + (1636439517245572654726858151090892267983953785856033452053532166748294837030487896685296869612565738181659301715548513862921896275113 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) = (1615022002638733168108656551842388160832121203858224469829009117106601193377700100996906995555483173443084094665966476908548279122359165822761357913 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G002082F02AtanSeries.lo) = N3.frac (1615022002638733168108656551842388160832121203858224469829009117106601193377700100996906995555483173443084094665966476908548279122359165822761357913) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 429 : Nat) : Int) + (1636439517302368282565068027342087245372583687644859988976218379570482324293132644702972670327208440261870484986018427294107026117463 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) = (1615022002644149621275914316908808437735115318611332660589047542636318747936568413901881114505826029685268431365779450000301486990945365000792911271 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G002082F02AtanSeries.hi) = N3.frac (1615022002644149621275914316908808437735115318611332660589047542636318747936568413901881114505826029685268431365779450000301486990945365000792911271) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G002082F02AtanShifted.lo = N3.frac (1615022002638733168108656551842388160832121203858224469829009117106601193377700100996906995555483173443084094665966476908548279122359165822761357913) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_b88969e7454be7e4
  have hBridge21 : q11EdgeS005G002082F02AtanShifted.hi = N3.frac (1615022002644149621275914316908808437735115318611332660589047542636318747936568413901881114505826029685268431365779450000301486990945365000792911271) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_22a8c1e73baa2bf8
  have hInt22 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1615022002638733168108656551842388160832121203858224469829009117106601193377700100996906995555483173443084094665966476908548279122359165822761357913 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) = (1615022002638733168108656551842388160832121203858224469829009117106601193377700100996906995555483173443084094665966476908548279122359165822761357913 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G002082F02AtanSeries.lo) = q11EdgeS005G002082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1615022002644149621275914316908808437735115318611332660589047542636318747936568413901881114505826029685268431365779450000301486990945365000792911271 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) = (1615022002644149621275914316908808437735115318611332660589047542636318747936568413901881114505826029685268431365779450000301486990945365000792911271 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G002082F02AtanSeries.hi) = q11EdgeS005G002082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G002082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cef30f0ca344696e : q11EdgeS005G002082F02AtanPositive.lo = N3.frac (7739782044178163324752720343650973701846459977408759596685218188353956129507155142645652990232724116245817777692355357529829759722436606444276994649) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_799466cfc1124eac : q11EdgeS005G002082F02AtanPositive.hi = N3.frac (7739782044183579777949755374831550726889243117212203958934327102827799731588700460533762718049306617060697762376425305627542713736689982797123759527) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := by simp only [q11EdgeS005G002082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F02AtanPositive_exact : atanP q11EdgeS005G002082F02AtanMagnitude = q11EdgeS005G002082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G002082F02AtanMagnitude q11EdgeS005G002082F02AtanReduced q11EdgeS005G002082F02AtanShifted q11EdgeS005G002082F02AtanPositive
    q11EdgeS005G002082F02AtanReduced_exact q11EdgeS005G002082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F02AtanMagnitude = N3.frac (1958336101801535334229) (544481961637500000000) := by simp only [q11EdgeS005G002082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 544481961637500000000 < (1958336101801535334229 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G002082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G002082F02AtanShifted.lo = N3.frac (1615022002638733168108656551842388160832121203858224469829009117106601193377700100996906995555483173443084094665966476908548279122359165822761357913) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_b88969e7454be7e4
  have hBridge24 : q11EdgeS005G002082F02AtanShifted.hi = N3.frac (1615022002644149621275914316908808437735115318611332660589047542636318747936568413901881114505826029685268431365779450000301486990945365000792911271) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_22a8c1e73baa2bf8
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) - (1615022002644149621275914316908808437735115318611332660589047542636318747936568413901881114505826029685268431365779450000301486990945365000792911271 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) = (7739782044178163324752720343650973701846459977408759596685218188353956129507155142645652990232724116245817777692355357529829759722436606444276994649 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G002082F02AtanShifted.hi) = N3.frac (7739782044178163324752720343650973701846459977408759596685218188353956129507155142645652990232724116245817777692355357529829759722436606444276994649) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) - (1615022002638733168108656551842388160832121203858224469829009117106601193377700100996906995555483173443084094665966476908548279122359165822761357913 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) = (7739782044183579777949755374831550726889243117212203958934327102827799731588700460533762718049306617060697762376425305627542713736689982797123759527 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G002082F02AtanShifted.lo) = N3.frac (7739782044183579777949755374831550726889243117212203958934327102827799731588700460533762718049306617060697762376425305627542713736689982797123759527) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G002082F02AtanPositive.lo = N3.frac (7739782044178163324752720343650973701846459977408759596685218188353956129507155142645652990232724116245817777692355357529829759722436606444276994649) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_cef30f0ca344696e
  have hBridge46 : q11EdgeS005G002082F02AtanPositive.hi = N3.frac (7739782044183579777949755374831550726889243117212203958934327102827799731588700460533762718049306617060697762376425305627542713736689982797123759527) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_799466cfc1124eac
  have hInt47 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (7739782044178163324752720343650973701846459977408759596685218188353956129507155142645652990232724116245817777692355357529829759722436606444276994649 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) = (7739782044178163324752720343650973701846459977408759596685218188353956129507155142645652990232724116245817777692355357529829759722436606444276994649 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G002082F02AtanShifted.hi) = q11EdgeS005G002082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (7739782044183579777949755374831550726889243117212203958934327102827799731588700460533762718049306617060697762376425305627542713736689982797123759527 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) = (7739782044183579777949755374831550726889243117212203958934327102827799731588700460533762718049306617060697762376425305627542713736689982797123759527 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G002082F02AtanShifted.lo) = q11EdgeS005G002082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G002082F02AtanValue_exact : atanI q11EdgeS005G002082F02AtanArgument = q11EdgeS005G002082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G002082F02AtanArgument q11EdgeS005G002082F02AtanMagnitude q11EdgeS005G002082F02AtanPositive q11EdgeS005G002082F02AtanValue
    q11EdgeS005G002082F02AtanMagnitude_exact q11EdgeS005G002082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F02AtanArgument = N3.frac (1958336101801535334229) (544481961637500000000) := by simp only [q11EdgeS005G002082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 544481961637500000000 ≤ (1958336101801535334229 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G002082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082F02AtanPositive.lo = N3.frac (7739782044178163324752720343650973701846459977408759596685218188353956129507155142645652990232724116245817777692355357529829759722436606444276994649) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_cef30f0ca344696e
  have hBridge10 : q11EdgeS005G002082F02AtanPositive.hi = N3.frac (7739782044183579777949755374831550726889243117212203958934327102827799731588700460533762718049306617060697762376425305627542713736689982797123759527) (((4295825958251953125 * 2 ^ 429 : Nat) : Int)) := root158SharedFracBridge_799466cfc1124eac
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1428939164764 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) ≤ (7739782044178163324752720343650973701846459977408759596685218188353956129507155142645652990232724116245817777692355357529829759722436606444276994649 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2088388743959623611543812722598781275827328474295334164607502189490672894902412340839904884701434983775654167046864502425058844516489825951231770624 rfl
  have hInt13 : (7739782044178163324752720343650973701846459977408759596685218188353956129507155142645652990232724116245817777692355357529829759722436606444276994649 : Int) * 1099511627776 < ((1428939164764 : Int)+1) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3867064478871726016413992287468453021986769314529875339927898807136448878345516573699224712149960017416295062086570932537983459483510174048768229375 rfl
  have hBridge14 : (rdn q11EdgeS005G002082F02AtanPositive.lo) = N3.frac (1428939164764) 1099511627776 := root129_rdn_cert (1428939164764 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 429) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1428939164766 : Int)-1) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) < (7739782044183579777949755374831550726889243117212203958934327102827799731588700460533762718049306617060697762376425305627542713736689982797123759527 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2088388792572780373837167512269553064666518113438071618720246692786665482321380893611707124215578384647402667473633838475179879538982408456557821951 rfl
  have hInt17 : (7739782044183579777949755374831550726889243117212203958934327102827799731588700460533762718049306617060697762376425305627542713736689982797123759527 : Int) * 1099511627776 ≤ (1428939164766 : Int) * ((4295825958251953125 * 2 ^ 429 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3867064430258569254120637497797681233147579675387137885815154303840456290926548020927422472635816616544546561659801596487862424461017591543442178048 rfl
  have hBridge18 : (rup q11EdgeS005G002082F02AtanPositive.hi) = N3.frac (1428939164766) 1099511627776 := root129_rup_cert (1428939164766 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G002082F02AtanValue.lo = N3.frac (357234791191) (274877906944) := by simp only [q11EdgeS005G002082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G002082F02AtanValue.hi = N3.frac (714469582383) (549755813888) := by simp only [q11EdgeS005G002082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1428939164764 : Int) * 274877906944 = (357234791191 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G002082F02AtanPositive.lo) = q11EdgeS005G002082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1428939164766 : Int) * 549755813888 = (714469582383 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G002082F02AtanPositive.hi) = q11EdgeS005G002082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G002082F02 : EV := ⟨⟨((211951277419 : Rat) / 68719476736), ((3391220438711 : Rat) / 1099511627776)⟩, ⟨((3113275996135 : Rat) / 2199023255552), ((3113275996137 : Rat) / 2199023255552)⟩, ⟨((357234791191 : Rat) / 274877906944), ((714469582383 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G002082F02AtU_exact : edge q11EdgeS005G002082F02U q11EdgeS005G002082Y = q11EdgeS005G002082F02 := by
  refine q11Edge082_exact q11EdgeS005G002082F02U q11EdgeS005G002082Y q11EdgeS005G002082F02LogArgument q11EdgeS005G002082F02AtanArgument q11EdgeS005G002082F02LogValue q11EdgeS005G002082F02AtanValue q11EdgeS005G002082F02
    q11EdgeS005G002082F02LogArgument_exact q11EdgeS005G002082F02AtanArgument_exact q11EdgeS005G002082F02LogValue_exact q11EdgeS005G002082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F02U = N3.frac (1958336101801535334229) (493403098902687605000) := by simp only [q11EdgeS005G002082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (493403098902687605000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 493403098902687605000 ≤ (1958336101801535334229 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G002082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (98680619780537521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 98680619780537521 ≤ (108896392327500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G002082F02LogValue.lo = N3.frac (3113275996135) (1099511627776) := by simp only [q11EdgeS005G002082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G002082F02LogValue.hi = N3.frac (3113275996137) (1099511627776) := by simp only [q11EdgeS005G002082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3113275996135 : Int) * (2199023255552 : Int) = (3113275996135 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F02LogValue.lo) = N3.frac (3113275996135) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3113275996137 : Int) * (2199023255552 : Int) = (3113275996137 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F02LogValue.hi) = N3.frac (3113275996137) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G002082F02AtanValue.lo = N3.frac (357234791191) (274877906944) := by simp only [q11EdgeS005G002082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G002082F02AtanValue.hi = N3.frac (714469582383) (549755813888) := by simp only [q11EdgeS005G002082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3113275996135 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (914252740583 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F02LogValue.lo) - (1 : Rat)) = N3.frac (914252740583) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1958336101801535334229 : Int) * (914252740583 : Int) * (1085004888848433535989537832960000 : Int) = (1790414148054682562875974137315507 : Int) * 493403098902687605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F02LogValue.lo) - (1 : Rat))) = N3.frac (1790414148054682562875974137315507) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (847660069412838699991826432 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108896392327500000 : Int) * (357234791191 : Int) * (847660069412838699991826432 : Int) = (1215674374205239905845390625 : Int) * 98680619780537521 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G002082Y * q11EdgeS005G002082F02AtanValue.lo) = N3.frac (1215674374205239905845390625) (847660069412838699991826432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (847660069412838699991826432 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((1790414148054682562875974137315507 : Int) * 847660069412838699991826432 + (1215674374205239905845390625 : Int) * 1085004888848433535989537832960000) * (1085004888848433535989537832960000 : Int) = (3346477347037389642358074137315507 : Int) * 1085004888848433535989537832960000 * 847660069412838699991826432 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F02AtanValue.lo)) = N3.frac (3346477347037389642358074137315507) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3113275996137 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (914252740585 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F02LogValue.hi) - (1 : Rat)) = N3.frac (914252740585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (217000977769686707197907566592000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1958336101801535334229 : Int) * (914252740585 : Int) * (217000977769686707197907566592000 : Int) = (358082829611719847015915441596793 : Int) * 493403098902687605000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F02LogValue.hi) - (1 : Rat))) = N3.frac (358082829611719847015915441596793) (217000977769686707197907566592000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1695320138825677399983652864 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (108896392327500000 : Int) * (714469582383 : Int) * (1695320138825677399983652864 : Int) = (2431348748413882823951015625 : Int) * 98680619780537521 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G002082Y * q11EdgeS005G002082F02AtanValue.hi) = N3.frac (2431348748413882823951015625) (1695320138825677399983652864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (217000977769686707197907566592000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1695320138825677399983652864 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (217000977769686707197907566592000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((358082829611719847015915441596793 : Int) * 1695320138825677399983652864 + (2431348748413882823951015625 : Int) * 217000977769686707197907566592000) * (217000977769686707197907566592000 : Int) = (669295469408696848481645441596793 : Int) * 217000977769686707197907566592000 * 1695320138825677399983652864 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F02AtanValue.hi)) = N3.frac (669295469408696848481645441596793) (217000977769686707197907566592000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1085004888848433535989537832960000 : Nat) := by decide +kernel
  have hInt79 : (3391220438704 : Int) * 1085004888848433535989537832960000 ≤ (3346477347037389642358074137315507 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3346477347037389642358074137315507 : Int) * 1099511627776 < ((3391220438704 : Int)+1) * 1085004888848433535989537832960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F02AtanValue.lo))) = N3.frac (3391220438704) 1099511627776 := root129_rdn_cert (3391220438704 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (217000977769686707197907566592000 : Nat) := by decide +kernel
  have hInt83 : ((3391220438711 : Int)-1) * 217000977769686707197907566592000 < (669295469408696848481645441596793 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (669295469408696848481645441596793 : Int) * 1099511627776 ≤ (3391220438711 : Int) * 217000977769686707197907566592000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F02AtanValue.hi))) = N3.frac (3391220438711) 1099511627776 := root129_rup_cert (3391220438711 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G002082F02.g.lo = N3.frac (211951277419) (68719476736) := by simp only [q11EdgeS005G002082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (3391220438704 : Int) * 68719476736 = (211951277419 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F02AtanValue.lo))) = q11EdgeS005G002082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G002082F02.g.hi = N3.frac (3391220438711) (1099511627776) := by simp only [q11EdgeS005G002082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3391220438711 : Int) * 1099511627776 = (3391220438711 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G002082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F02AtanValue.hi))) = q11EdgeS005G002082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G002082F02.l.lo = N3.frac (3113275996135) (2199023255552) := by simp only [q11EdgeS005G002082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3113275996135 : Int) * 2199023255552 = (3113275996135 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F02LogValue.lo) = q11EdgeS005G002082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G002082F02.l.hi = N3.frac (3113275996137) (2199023255552) := by simp only [q11EdgeS005G002082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3113275996137 : Int) * 2199023255552 = (3113275996137 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F02LogValue.hi) = q11EdgeS005G002082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G002082F02.a.lo = N3.frac (357234791191) (274877906944) := by simp only [q11EdgeS005G002082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (357234791191 : Int) * 274877906944 = (357234791191 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G002082F02AtanValue.lo = q11EdgeS005G002082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G002082F02.a.hi = N3.frac (714469582383) (549755813888) := by simp only [q11EdgeS005G002082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (714469582383 : Int) * 549755813888 = (714469582383 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G002082F02AtanValue.hi = q11EdgeS005G002082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G002082F02_exact : edge (q11EdgeS005G002082X + frequencyEdge 2) q11EdgeS005G002082Y = q11EdgeS005G002082F02 := by
  rw [q11EdgeS005G002082F02U_exact]
  exact q11EdgeS005G002082F02AtU_exact

end Li2Lean.P0.Q11Data
end
