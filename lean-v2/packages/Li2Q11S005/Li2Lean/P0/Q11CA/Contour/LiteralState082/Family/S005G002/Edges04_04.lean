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

def q11EdgeS005G002082P04U : Rat := ((354776030367800617979 : Rat) / 493403098902687605000)
def q11EdgeS005G002082P04LogArgument : Rat := ((422326638272154607972956031325734298044441 : Rat) / 243446618006775326481245492220636025000000)
def q11EdgeS005G002082P04AtanArgument : Rat := ((354776030367800617979 : Rat) / 544481961637500000000)
theorem q11EdgeS005G002082P04U_exact : q11EdgeS005G002082X - pinnedEdge 4 = q11EdgeS005G002082P04U := by
  have hBridge1 : q11EdgeS005G002082X = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((724828354544816321729 : Int) * 32 - (24 : Int) * 493403098902687605000) * (493403098902687605000 : Int) = (354776030367800617979 : Int) * 493403098902687605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082X - pinnedEdge 4) = N3.frac (354776030367800617979) (493403098902687605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G002082P04U = N3.frac (354776030367800617979) (493403098902687605000) := by simp only [q11EdgeS005G002082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (354776030367800617979 : Int) * 493403098902687605000 = (354776030367800617979 : Int) * 493403098902687605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G002082X - pinnedEdge 4) = q11EdgeS005G002082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G002082P04LogArgument_exact : q11EdgeS005G002082P04U ^ 2 + q11EdgeS005G002082Y ^ 2 = q11EdgeS005G002082P04LogArgument := by
  have hBridge1 : q11EdgeS005G002082P04U = N3.frac (354776030367800617979) (493403098902687605000) := by simp only [q11EdgeS005G002082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (354776030367800617979 : Int) * (354776030367800617979 : Int) * (243446618006775326481245492220636025000000 : Int) = (125866031723534586291549781325734298044441 : Int) * 493403098902687605000 * 493403098902687605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P04U * q11EdgeS005G002082P04U) = N3.frac (125866031723534586291549781325734298044441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P04U ^ 2) = (q11EdgeS005G002082P04U * q11EdgeS005G002082P04U) := pow_two q11EdgeS005G002082P04U
  have hBridge8 : (q11EdgeS005G002082P04U ^ 2) = N3.frac (125866031723534586291549781325734298044441) (243446618006775326481245492220636025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((125866031723534586291549781325734298044441 : Int) * 9737864720271013059249819688825441 + (11858424261944800867256250000000000 : Int) * 243446618006775326481245492220636025000000) * (243446618006775326481245492220636025000000 : Int) = (422326638272154607972956031325734298044441 : Int) * 243446618006775326481245492220636025000000 * 9737864720271013059249819688825441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G002082P04U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = N3.frac (422326638272154607972956031325734298044441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G002082P04LogArgument = N3.frac (422326638272154607972956031325734298044441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (422326638272154607972956031325734298044441 : Int) * 243446618006775326481245492220636025000000 = (422326638272154607972956031325734298044441 : Int) * 243446618006775326481245492220636025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G002082P04U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = q11EdgeS005G002082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G002082P04AtanArgument_exact : q11EdgeS005G002082P04U / q11EdgeS005G002082Y = q11EdgeS005G002082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G002082P04U = N3.frac (354776030367800617979) (493403098902687605000) := by simp only [q11EdgeS005G002082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (108896392327500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (354776030367800617979 : Int) * 98680619780537521 * (544481961637500000000 : Int) = (354776030367800617979 : Int) * 493403098902687605000 * (108896392327500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P04U / q11EdgeS005G002082Y) = N3.frac (354776030367800617979) (544481961637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G002082P04AtanArgument = N3.frac (354776030367800617979) (544481961637500000000) := by simp only [q11EdgeS005G002082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (354776030367800617979 : Int) * 544481961637500000000 = (354776030367800617979 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P04U / q11EdgeS005G002082Y) = q11EdgeS005G002082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G002082P04LogK : Int := 1
def q11EdgeS005G002082P04LogDown : Rat := ((14901657821 : Rat) / 17179869184)
def q11EdgeS005G002082P04LogUp : Rat := ((953706100545 : Rat) / 1099511627776)
def q11EdgeS005G002082P04LogY : Rat := ((-2278211363 : Rat) / 32081527005)
theorem q11EdgeS005G002082P04LogK_exact : logRed q11EdgeS005G002082P04LogArgument = q11EdgeS005G002082P04LogK := by
  have hBridge1 : q11EdgeS005G002082P04LogArgument = N3.frac (422326638272154607972956031325734298044441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (243446618006775326481245492220636025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (65794776634440050988366763206019865045161 : Int) * 422326638272154607972956031325734298044441 + (-114139547550079503215798705451572748758658 : Int) * 243446618006775326481245492220636025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G002082P04LogArgument.num = (422326638272154607972956031325734298044441 : Int) ∧ q11EdgeS005G002082P04LogArgument.den = (243446618006775326481245492220636025000000 : Nat) := N3.canonical hInt2 (65794776634440050988366763206019865045161) (-114139547550079503215798705451572748758658) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 422326638272154607972956031325734298044441 := by decide +kernel
  have hInt6 : (422326638272154607972956031325734298044441 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 422326638272154607972956031325734298044441 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 243446618006775326481245492220636025000000 := by decide +kernel
  have hInt9 : (243446618006775326481245492220636025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 243446618006775326481245492220636025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (486893236013550652962490984441272050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (422326638272154607972956031325734298044441 : Int) * 1 * (486893236013550652962490984441272050000000 : Int) = (422326638272154607972956031325734298044441 : Int) * 243446618006775326481245492220636025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P04LogArgument / pow2z (1 : Int)) = N3.frac (422326638272154607972956031325734298044441) (486893236013550652962490984441272050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (486893236013550652962490984441272050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (422326638272154607972956031325734298044441 : Int) * 3 ≤ (4 : Int) * 486893236013550652962490984441272050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G002082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (486893236013550652962490984441272050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 486893236013550652962490984441272050000000 ≤ (422326638272154607972956031325734298044441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G002082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 137 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G002082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G002082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 422326638272154607972956031325734298044441 : Int) - (Nat.log2 243446618006775326481245492220636025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G002082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G002082P04LogDown_exact : rdn (q11EdgeS005G002082P04LogArgument / pow2z q11EdgeS005G002082P04LogK) = q11EdgeS005G002082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G002082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P04LogArgument = N3.frac (422326638272154607972956031325734298044441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (486893236013550652962490984441272050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (422326638272154607972956031325734298044441 : Int) * 1 * (486893236013550652962490984441272050000000 : Int) = (422326638272154607972956031325734298044441 : Int) * 243446618006775326481245492220636025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P04LogArgument / pow2z q11EdgeS005G002082P04LogK) = N3.frac (422326638272154607972956031325734298044441) (486893236013550652962490984441272050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (486893236013550652962490984441272050000000 : Nat) := by decide +kernel
  have hInt17 : (953706100544 : Int) * 486893236013550652962490984441272050000000 ≤ (422326638272154607972956031325734298044441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (422326638272154607972956031325734298044441 : Int) * 1099511627776 < ((953706100544 : Int)+1) * 486893236013550652962490984441272050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G002082P04LogArgument / pow2z q11EdgeS005G002082P04LogK)) = N3.frac (953706100544) 1099511627776 := root129_rdn_cert (953706100544 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P04LogDown = N3.frac (14901657821) (17179869184) := by simp only [q11EdgeS005G002082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (953706100544 : Int) * 17179869184 = (14901657821 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G002082P04LogArgument / pow2z q11EdgeS005G002082P04LogK)) = q11EdgeS005G002082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P04LogUp_exact : rup (q11EdgeS005G002082P04LogArgument / pow2z q11EdgeS005G002082P04LogK) = q11EdgeS005G002082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G002082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G002082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P04LogArgument = N3.frac (422326638272154607972956031325734298044441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (486893236013550652962490984441272050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (422326638272154607972956031325734298044441 : Int) * 1 * (486893236013550652962490984441272050000000 : Int) = (422326638272154607972956031325734298044441 : Int) * 243446618006775326481245492220636025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P04LogArgument / pow2z q11EdgeS005G002082P04LogK) = N3.frac (422326638272154607972956031325734298044441) (486893236013550652962490984441272050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (486893236013550652962490984441272050000000 : Nat) := by decide +kernel
  have hInt17 : ((953706100545 : Int)-1) * 486893236013550652962490984441272050000000 < (422326638272154607972956031325734298044441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (422326638272154607972956031325734298044441 : Int) * 1099511627776 ≤ (953706100545 : Int) * 486893236013550652962490984441272050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G002082P04LogArgument / pow2z q11EdgeS005G002082P04LogK)) = N3.frac (953706100545) 1099511627776 := root129_rup_cert (953706100545 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082P04LogUp = N3.frac (953706100545) (1099511627776) := by simp only [q11EdgeS005G002082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (953706100545 : Int) * 1099511627776 = (953706100545 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G002082P04LogArgument / pow2z q11EdgeS005G002082P04LogK)) = q11EdgeS005G002082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082P04LogY_exact : logCoordinate q11EdgeS005G002082P04LogDown = q11EdgeS005G002082P04LogY := by
  have hBridge1 : q11EdgeS005G002082P04LogDown = N3.frac (14901657821) (17179869184) := by simp only [q11EdgeS005G002082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((14901657821 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-2278211363 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082P04LogDown - (1 : Rat)) = N3.frac (-2278211363) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((14901657821 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (32081527005 : Int) * 17179869184 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082P04LogDown + (1 : Rat)) = N3.frac (32081527005) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-2278211363 : Int) * 17179869184 * (32081527005 : Int) = (-2278211363 : Int) * 17179869184 * (32081527005 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G002082P04LogDown - (1 : Rat)) / (q11EdgeS005G002082P04LogDown + (1 : Rat))) = N3.frac (-2278211363) (32081527005) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G002082P04LogDown = ((q11EdgeS005G002082P04LogDown - (1 : Rat)) / (q11EdgeS005G002082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G002082P04LogDown = N3.frac (-2278211363) (32081527005) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G002082P04LogY = N3.frac (-2278211363) (32081527005) := by simp only [q11EdgeS005G002082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-2278211363 : Int) * 32081527005 = (-2278211363 : Int) * 32081527005 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G002082P04LogDown = q11EdgeS005G002082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G002082P04LogH0 : Rat := ((29692817991593033738139952511947056902125955803189447363788581160895062398552268190064241968073308935804756 : Rat) / 29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375)
def q11EdgeS005G002082P04LogH1 : Rat := ((9629534118331318277543802835243608024723714442085881578432259366709045670633568101349 : Rat) / 28801142930252767097511480747969133567840076876580248327893762290349902906391468359375)
def q11EdgeS005G002082P04LogH2 : Rat := ((5616908308783324287520505928670755751917728681140487146189249696 : Rat) / 27983347101569636182906060282206192473569626053995712358827484375)
def q11EdgeS005G002082P04LogH3 : Rat := ((3899407564388863059828222404687622253164109 : Rat) / 27188772226965693240136690087033809579849375)
def q11EdgeS005G002082P04LogH4 : Rat := ((421043716586241030748 : Rat) / 3773822708232662323425)
def q11EdgeS005G002082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P04LogP1 : Rat := ((5190247014502317769 : Rat) / 1029224374972544270025)
def q11EdgeS005G002082P04LogP2 : Rat := ((26938664071550222797515106673053137361 : Rat) / 1059302814037624411953377535858460113500625)
def q11EdgeS005G002082P04LogP3 : Rat := ((139818320772044395862099073316806247579067154431628067609 : Rat) / 1090260276684531279853482868137903602866349067038793988006265625)
def q11EdgeS005G002082P04LogP4 : Rat := ((725691621959830827254233369553123140679263571683413109181476243485134044321 : Rat) / 1122122451828029886916031717453342866279483514671957727060795933390255957391875390625)
def q11EdgeS005G002082P04LogP5 : Rat := ((3766518774326356575626288193946026797284127027657090665148596704170046489680767225303271839849 : Rat) / 1154915779125362976806198088164697050874275519313386989399271059487331855280938625131610048391152353515625)
def q11EdgeS005G002082P04LogP6 : Rat := ((19549162823514301385759837391498895325101931102119888188360088990056994291226234653682096426029218319879474976881 : Rat) / 1188667470916230700675966015852452056635408259386638206965575131072812375497998160512631416142942302251274031162164258056640625)
theorem q11EdgeS005G002082P04LogH6_exact : hsum (q11EdgeS005G002082P04LogY ^ 2) 6 0 = q11EdgeS005G002082P04LogH6 := by
  have hBridge1 : q11EdgeS005G002082P04LogY = N3.frac (-2278211363) (32081527005) := by simp only [q11EdgeS005G002082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2278211363 : Int) * (-2278211363 : Int) * (1029224374972544270025 : Int) = (5190247014502317769 : Int) * 32081527005 * 32081527005 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) = N3.frac (5190247014502317769) (1029224374972544270025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P04LogY ^ 2) = (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) := pow_two q11EdgeS005G002082P04LogY
  have hBridge8 : (q11EdgeS005G002082P04LogY ^ 2) = N3.frac (5190247014502317769) (1029224374972544270025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G002082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G002082P04LogH5_exact : hsum (q11EdgeS005G002082P04LogY ^ 2) 5 1 = q11EdgeS005G002082P04LogH5 := by
  have hBridge1 : q11EdgeS005G002082P04LogY = N3.frac (-2278211363) (32081527005) := by simp only [q11EdgeS005G002082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2278211363 : Int) * (-2278211363 : Int) * (1029224374972544270025 : Int) = (5190247014502317769 : Int) * 32081527005 * 32081527005 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) = N3.frac (5190247014502317769) (1029224374972544270025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P04LogY ^ 2) = (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) := pow_two q11EdgeS005G002082P04LogY
  have hBridge8 : (q11EdgeS005G002082P04LogY ^ 2) = N3.frac (5190247014502317769) (1029224374972544270025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5190247014502317769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1029224374972544270025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH6)) = q11EdgeS005G002082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P04LogY ^ 2) 5 0 q11EdgeS005G002082P04LogH6 q11EdgeS005G002082P04LogH5 q11EdgeS005G002082P04LogH6_exact hBridge32
theorem q11EdgeS005G002082P04LogH4_exact : hsum (q11EdgeS005G002082P04LogY ^ 2) 4 2 = q11EdgeS005G002082P04LogH4 := by
  have hBridge1 : q11EdgeS005G002082P04LogY = N3.frac (-2278211363) (32081527005) := by simp only [q11EdgeS005G002082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2278211363 : Int) * (-2278211363 : Int) * (1029224374972544270025 : Int) = (5190247014502317769 : Int) * 32081527005 * 32081527005 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) = N3.frac (5190247014502317769) (1029224374972544270025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P04LogY ^ 2) = (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) := pow_two q11EdgeS005G002082P04LogY
  have hBridge8 : (q11EdgeS005G002082P04LogY ^ 2) = N3.frac (5190247014502317769) (1029224374972544270025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P04LogH4 = N3.frac (421043716586241030748) (3773822708232662323425) := by simp only [q11EdgeS005G002082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11321468124697986970275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5190247014502317769 : Int) * (1 : Int) * (11321468124697986970275 : Int) = (5190247014502317769 : Int) * 1029224374972544270025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH5) = N3.frac (5190247014502317769) (11321468124697986970275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11321468124697986970275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3773822708232662323425 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11321468124697986970275 + (5190247014502317769 : Int) * 9) * (3773822708232662323425 : Int) = (421043716586241030748 : Int) * 9 * 11321468124697986970275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH5)) = N3.frac (421043716586241030748) (3773822708232662323425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3773822708232662323425 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3773822708232662323425 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (421043716586241030748 : Int) * 3773822708232662323425 = (421043716586241030748 : Int) * 3773822708232662323425 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH5)) = q11EdgeS005G002082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P04LogY ^ 2) 4 1 q11EdgeS005G002082P04LogH5 q11EdgeS005G002082P04LogH4 q11EdgeS005G002082P04LogH5_exact hBridge32
theorem q11EdgeS005G002082P04LogH3_exact : hsum (q11EdgeS005G002082P04LogY ^ 2) 3 3 = q11EdgeS005G002082P04LogH3 := by
  have hBridge1 : q11EdgeS005G002082P04LogY = N3.frac (-2278211363) (32081527005) := by simp only [q11EdgeS005G002082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2278211363 : Int) * (-2278211363 : Int) * (1029224374972544270025 : Int) = (5190247014502317769 : Int) * 32081527005 * 32081527005 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) = N3.frac (5190247014502317769) (1029224374972544270025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P04LogY ^ 2) = (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) := pow_two q11EdgeS005G002082P04LogY
  have hBridge8 : (q11EdgeS005G002082P04LogY ^ 2) = N3.frac (5190247014502317769) (1029224374972544270025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P04LogH3 = N3.frac (3899407564388863059828222404687622253164109) (27188772226965693240136690087033809579849375) := by simp only [q11EdgeS005G002082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P04LogH4 = N3.frac (421043716586241030748) (3773822708232662323425) := by simp only [q11EdgeS005G002082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3773822708232662323425 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3884110318137956177162384298147687082835625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5190247014502317769 : Int) * (421043716586241030748 : Int) * (3884110318137956177162384298147687082835625 : Int) = (2185320892986697523691158077133595761212 : Int) * 1029224374972544270025 * 3773822708232662323425 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH4) = N3.frac (2185320892986697523691158077133595761212) (3884110318137956177162384298147687082835625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3884110318137956177162384298147687082835625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27188772226965693240136690087033809579849375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3884110318137956177162384298147687082835625 + (2185320892986697523691158077133595761212 : Int) * 7) * (27188772226965693240136690087033809579849375 : Int) = (3899407564388863059828222404687622253164109 : Int) * 7 * 3884110318137956177162384298147687082835625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH4)) = N3.frac (3899407564388863059828222404687622253164109) (27188772226965693240136690087033809579849375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27188772226965693240136690087033809579849375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27188772226965693240136690087033809579849375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3899407564388863059828222404687622253164109 : Int) * 27188772226965693240136690087033809579849375 = (3899407564388863059828222404687622253164109 : Int) * 27188772226965693240136690087033809579849375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH4)) = q11EdgeS005G002082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P04LogY ^ 2) 3 2 q11EdgeS005G002082P04LogH4 q11EdgeS005G002082P04LogH3 q11EdgeS005G002082P04LogH4_exact hBridge32
theorem q11EdgeS005G002082P04LogH2_exact : hsum (q11EdgeS005G002082P04LogY ^ 2) 2 4 = q11EdgeS005G002082P04LogH2 := by
  have hBridge1 : q11EdgeS005G002082P04LogY = N3.frac (-2278211363) (32081527005) := by simp only [q11EdgeS005G002082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2278211363 : Int) * (-2278211363 : Int) * (1029224374972544270025 : Int) = (5190247014502317769 : Int) * 32081527005 * 32081527005 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) = N3.frac (5190247014502317769) (1029224374972544270025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P04LogY ^ 2) = (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) := pow_two q11EdgeS005G002082P04LogY
  have hBridge8 : (q11EdgeS005G002082P04LogY ^ 2) = N3.frac (5190247014502317769) (1029224374972544270025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P04LogH2 = N3.frac (5616908308783324287520505928670755751917728681140487146189249696) (27983347101569636182906060282206192473569626053995712358827484375) := by simp only [q11EdgeS005G002082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P04LogH3 = N3.frac (3899407564388863059828222404687622253164109) (27188772226965693240136690087033809579849375) := by simp only [q11EdgeS005G002082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27188772226965693240136690087033809579849375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27983347101569636182906060282206192473569626053995712358827484375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5190247014502317769 : Int) * (3899407564388863059828222404687622253164109 : Int) * (27983347101569636182906060282206192473569626053995712358827484375 : Int) = (20238888469397050939293872229517257203803470341344674423752821 : Int) * 1029224374972544270025 * 27188772226965693240136690087033809579849375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH3) = N3.frac (20238888469397050939293872229517257203803470341344674423752821) (27983347101569636182906060282206192473569626053995712358827484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27983347101569636182906060282206192473569626053995712358827484375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (27983347101569636182906060282206192473569626053995712358827484375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 27983347101569636182906060282206192473569626053995712358827484375 + (20238888469397050939293872229517257203803470341344674423752821 : Int) * 5) * (27983347101569636182906060282206192473569626053995712358827484375 : Int) = (5616908308783324287520505928670755751917728681140487146189249696 : Int) * 5 * 27983347101569636182906060282206192473569626053995712358827484375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH3)) = N3.frac (5616908308783324287520505928670755751917728681140487146189249696) (27983347101569636182906060282206192473569626053995712358827484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27983347101569636182906060282206192473569626053995712358827484375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (27983347101569636182906060282206192473569626053995712358827484375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5616908308783324287520505928670755751917728681140487146189249696 : Int) * 27983347101569636182906060282206192473569626053995712358827484375 = (5616908308783324287520505928670755751917728681140487146189249696 : Int) * 27983347101569636182906060282206192473569626053995712358827484375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH3)) = q11EdgeS005G002082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P04LogY ^ 2) 2 3 q11EdgeS005G002082P04LogH3 q11EdgeS005G002082P04LogH2 q11EdgeS005G002082P04LogH3_exact hBridge32
theorem q11EdgeS005G002082P04LogH1_exact : hsum (q11EdgeS005G002082P04LogY ^ 2) 1 5 = q11EdgeS005G002082P04LogH1 := by
  have hBridge1 : q11EdgeS005G002082P04LogY = N3.frac (-2278211363) (32081527005) := by simp only [q11EdgeS005G002082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2278211363 : Int) * (-2278211363 : Int) * (1029224374972544270025 : Int) = (5190247014502317769 : Int) * 32081527005 * 32081527005 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) = N3.frac (5190247014502317769) (1029224374972544270025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P04LogY ^ 2) = (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) := pow_two q11EdgeS005G002082P04LogY
  have hBridge8 : (q11EdgeS005G002082P04LogY ^ 2) = N3.frac (5190247014502317769) (1029224374972544270025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P04LogH1 = N3.frac (9629534118331318277543802835243608024723714442085881578432259366709045670633568101349) (28801142930252767097511480747969133567840076876580248327893762290349902906391468359375) := by simp only [q11EdgeS005G002082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P04LogH2 = N3.frac (5616908308783324287520505928670755751917728681140487146189249696) (27983347101569636182906060282206192473569626053995712358827484375) := by simp only [q11EdgeS005G002082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (27983347101569636182906060282206192473569626053995712358827484375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28801142930252767097511480747969133567840076876580248327893762290349902906391468359375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5190247014502317769 : Int) * (5616908308783324287520505928670755751917728681140487146189249696 : Int) * (28801142930252767097511480747969133567840076876580248327893762290349902906391468359375 : Int) = (29153141580395911706642585920563502110355483225798802467671936592411368503078648224 : Int) * 1029224374972544270025 * 27983347101569636182906060282206192473569626053995712358827484375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH2) = N3.frac (29153141580395911706642585920563502110355483225798802467671936592411368503078648224) (28801142930252767097511480747969133567840076876580248327893762290349902906391468359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (28801142930252767097511480747969133567840076876580248327893762290349902906391468359375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28801142930252767097511480747969133567840076876580248327893762290349902906391468359375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 28801142930252767097511480747969133567840076876580248327893762290349902906391468359375 + (29153141580395911706642585920563502110355483225798802467671936592411368503078648224 : Int) * 3) * (28801142930252767097511480747969133567840076876580248327893762290349902906391468359375 : Int) = (9629534118331318277543802835243608024723714442085881578432259366709045670633568101349 : Int) * 3 * 28801142930252767097511480747969133567840076876580248327893762290349902906391468359375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH2)) = N3.frac (9629534118331318277543802835243608024723714442085881578432259366709045670633568101349) (28801142930252767097511480747969133567840076876580248327893762290349902906391468359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28801142930252767097511480747969133567840076876580248327893762290349902906391468359375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28801142930252767097511480747969133567840076876580248327893762290349902906391468359375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9629534118331318277543802835243608024723714442085881578432259366709045670633568101349 : Int) * 28801142930252767097511480747969133567840076876580248327893762290349902906391468359375 = (9629534118331318277543802835243608024723714442085881578432259366709045670633568101349 : Int) * 28801142930252767097511480747969133567840076876580248327893762290349902906391468359375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH2)) = q11EdgeS005G002082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P04LogY ^ 2) 1 4 q11EdgeS005G002082P04LogH2 q11EdgeS005G002082P04LogH1 q11EdgeS005G002082P04LogH2_exact hBridge32
theorem q11EdgeS005G002082P04LogH0_exact : hsum (q11EdgeS005G002082P04LogY ^ 2) 0 6 = q11EdgeS005G002082P04LogH0 := by
  have hBridge1 : q11EdgeS005G002082P04LogY = N3.frac (-2278211363) (32081527005) := by simp only [q11EdgeS005G002082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2278211363 : Int) * (-2278211363 : Int) * (1029224374972544270025 : Int) = (5190247014502317769 : Int) * 32081527005 * 32081527005 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) = N3.frac (5190247014502317769) (1029224374972544270025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P04LogY ^ 2) = (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) := pow_two q11EdgeS005G002082P04LogY
  have hBridge8 : (q11EdgeS005G002082P04LogY ^ 2) = N3.frac (5190247014502317769) (1029224374972544270025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082P04LogH0 = N3.frac (29692817991593033738139952511947056902125955803189447363788581160895062398552268190064241968073308935804756) (29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375) := by simp only [q11EdgeS005G002082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082P04LogH1 = N3.frac (9629534118331318277543802835243608024723714442085881578432259366709045670633568101349) (28801142930252767097511480747969133567840076876580248327893762290349902906391468359375) := by simp only [q11EdgeS005G002082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28801142930252767097511480747969133567840076876580248327893762290349902906391468359375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5190247014502317769 : Int) * (9629534118331318277543802835243608024723714442085881578432259366709045670633568101349 : Int) * (29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375 : Int) = (49979660708717333447534915719832596352884140812514635873957300720211446341510145019584059367065195570381 : Int) * 1029224374972544270025 * 28801142930252767097511480747969133567840076876580248327893762290349902906391468359375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH1) = N3.frac (49979660708717333447534915719832596352884140812514635873957300720211446341510145019584059367065195570381) (29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375 + (49979660708717333447534915719832596352884140812514635873957300720211446341510145019584059367065195570381 : Int) * 1) * (29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375 : Int) = (29692817991593033738139952511947056902125955803189447363788581160895062398552268190064241968073308935804756 : Int) * 1 * 29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH1)) = N3.frac (29692817991593033738139952511947056902125955803189447363788581160895062398552268190064241968073308935804756) (29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29692817991593033738139952511947056902125955803189447363788581160895062398552268190064241968073308935804756 : Int) * 29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375 = (29692817991593033738139952511947056902125955803189447363788581160895062398552268190064241968073308935804756 : Int) * 29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082P04LogY ^ 2) * q11EdgeS005G002082P04LogH1)) = q11EdgeS005G002082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082P04LogY ^ 2) 0 5 q11EdgeS005G002082P04LogH1 q11EdgeS005G002082P04LogH0 q11EdgeS005G002082P04LogH1_exact hBridge32
theorem q11EdgeS005G002082P04LogP0_exact : (q11EdgeS005G002082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P04LogP0 := by
  have hBridge1 : q11EdgeS005G002082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G002082P04LogP1_exact : (q11EdgeS005G002082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P04LogP1 := by
  have hBridge1 : q11EdgeS005G002082P04LogP1 = N3.frac (5190247014502317769) (1029224374972544270025) := by simp only [q11EdgeS005G002082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P04LogY = N3.frac (-2278211363) (32081527005) := by simp only [q11EdgeS005G002082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2278211363 : Int) * (-2278211363 : Int) * (1029224374972544270025 : Int) = (5190247014502317769 : Int) * 32081527005 * 32081527005 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) = N3.frac (5190247014502317769) (1029224374972544270025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P04LogY ^ 2) = (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) := pow_two q11EdgeS005G002082P04LogY
  have hBridge10 : (q11EdgeS005G002082P04LogY ^ 2) = N3.frac (5190247014502317769) (1029224374972544270025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5190247014502317769 : Int) * (1029224374972544270025 : Int) = (5190247014502317769 : Int) * 1 * 1029224374972544270025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P04LogP0 * (q11EdgeS005G002082P04LogY ^ 2)) = N3.frac (5190247014502317769) (1029224374972544270025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5190247014502317769 : Int) * 1029224374972544270025 = (5190247014502317769 : Int) * 1029224374972544270025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P04LogP0 * (q11EdgeS005G002082P04LogY ^ 2)) = q11EdgeS005G002082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P04LogY ^ 2) 0 q11EdgeS005G002082P04LogP0 q11EdgeS005G002082P04LogP1 q11EdgeS005G002082P04LogP0_exact hBridge19
theorem q11EdgeS005G002082P04LogP2_exact : (q11EdgeS005G002082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P04LogP2 := by
  have hBridge1 : q11EdgeS005G002082P04LogP2 = N3.frac (26938664071550222797515106673053137361) (1059302814037624411953377535858460113500625) := by simp only [q11EdgeS005G002082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P04LogP1 = N3.frac (5190247014502317769) (1029224374972544270025) := by simp only [q11EdgeS005G002082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P04LogY = N3.frac (-2278211363) (32081527005) := by simp only [q11EdgeS005G002082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2278211363 : Int) * (-2278211363 : Int) * (1029224374972544270025 : Int) = (5190247014502317769 : Int) * 32081527005 * 32081527005 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) = N3.frac (5190247014502317769) (1029224374972544270025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P04LogY ^ 2) = (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) := pow_two q11EdgeS005G002082P04LogY
  have hBridge10 : (q11EdgeS005G002082P04LogY ^ 2) = N3.frac (5190247014502317769) (1029224374972544270025) := hBridge9.trans hBridge8
  have hInt11 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1059302814037624411953377535858460113500625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5190247014502317769 : Int) * (5190247014502317769 : Int) * (1059302814037624411953377535858460113500625 : Int) = (26938664071550222797515106673053137361 : Int) * 1029224374972544270025 * 1029224374972544270025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P04LogP1 * (q11EdgeS005G002082P04LogY ^ 2)) = N3.frac (26938664071550222797515106673053137361) (1059302814037624411953377535858460113500625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1059302814037624411953377535858460113500625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1059302814037624411953377535858460113500625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26938664071550222797515106673053137361 : Int) * 1059302814037624411953377535858460113500625 = (26938664071550222797515106673053137361 : Int) * 1059302814037624411953377535858460113500625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P04LogP1 * (q11EdgeS005G002082P04LogY ^ 2)) = q11EdgeS005G002082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P04LogY ^ 2) 1 q11EdgeS005G002082P04LogP1 q11EdgeS005G002082P04LogP2 q11EdgeS005G002082P04LogP1_exact hBridge19
theorem q11EdgeS005G002082P04LogP3_exact : (q11EdgeS005G002082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P04LogP3 := by
  have hBridge1 : q11EdgeS005G002082P04LogP3 = N3.frac (139818320772044395862099073316806247579067154431628067609) (1090260276684531279853482868137903602866349067038793988006265625) := by simp only [q11EdgeS005G002082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P04LogP2 = N3.frac (26938664071550222797515106673053137361) (1059302814037624411953377535858460113500625) := by simp only [q11EdgeS005G002082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P04LogY = N3.frac (-2278211363) (32081527005) := by simp only [q11EdgeS005G002082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2278211363 : Int) * (-2278211363 : Int) * (1029224374972544270025 : Int) = (5190247014502317769 : Int) * 32081527005 * 32081527005 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) = N3.frac (5190247014502317769) (1029224374972544270025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P04LogY ^ 2) = (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) := pow_two q11EdgeS005G002082P04LogY
  have hBridge10 : (q11EdgeS005G002082P04LogY ^ 2) = N3.frac (5190247014502317769) (1029224374972544270025) := hBridge9.trans hBridge8
  have hInt11 : (1059302814037624411953377535858460113500625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1090260276684531279853482868137903602866349067038793988006265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26938664071550222797515106673053137361 : Int) * (5190247014502317769 : Int) * (1090260276684531279853482868137903602866349067038793988006265625 : Int) = (139818320772044395862099073316806247579067154431628067609 : Int) * 1059302814037624411953377535858460113500625 * 1029224374972544270025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P04LogP2 * (q11EdgeS005G002082P04LogY ^ 2)) = N3.frac (139818320772044395862099073316806247579067154431628067609) (1090260276684531279853482868137903602866349067038793988006265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1090260276684531279853482868137903602866349067038793988006265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1090260276684531279853482868137903602866349067038793988006265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (139818320772044395862099073316806247579067154431628067609 : Int) * 1090260276684531279853482868137903602866349067038793988006265625 = (139818320772044395862099073316806247579067154431628067609 : Int) * 1090260276684531279853482868137903602866349067038793988006265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P04LogP2 * (q11EdgeS005G002082P04LogY ^ 2)) = q11EdgeS005G002082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P04LogY ^ 2) 2 q11EdgeS005G002082P04LogP2 q11EdgeS005G002082P04LogP3 q11EdgeS005G002082P04LogP2_exact hBridge19
theorem q11EdgeS005G002082P04LogP4_exact : (q11EdgeS005G002082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P04LogP4 := by
  have hBridge1 : q11EdgeS005G002082P04LogP4 = N3.frac (725691621959830827254233369553123140679263571683413109181476243485134044321) (1122122451828029886916031717453342866279483514671957727060795933390255957391875390625) := by simp only [q11EdgeS005G002082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P04LogP3 = N3.frac (139818320772044395862099073316806247579067154431628067609) (1090260276684531279853482868137903602866349067038793988006265625) := by simp only [q11EdgeS005G002082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P04LogY = N3.frac (-2278211363) (32081527005) := by simp only [q11EdgeS005G002082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2278211363 : Int) * (-2278211363 : Int) * (1029224374972544270025 : Int) = (5190247014502317769 : Int) * 32081527005 * 32081527005 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) = N3.frac (5190247014502317769) (1029224374972544270025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P04LogY ^ 2) = (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) := pow_two q11EdgeS005G002082P04LogY
  have hBridge10 : (q11EdgeS005G002082P04LogY ^ 2) = N3.frac (5190247014502317769) (1029224374972544270025) := hBridge9.trans hBridge8
  have hInt11 : (1090260276684531279853482868137903602866349067038793988006265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1122122451828029886916031717453342866279483514671957727060795933390255957391875390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (139818320772044395862099073316806247579067154431628067609 : Int) * (5190247014502317769 : Int) * (1122122451828029886916031717453342866279483514671957727060795933390255957391875390625 : Int) = (725691621959830827254233369553123140679263571683413109181476243485134044321 : Int) * 1090260276684531279853482868137903602866349067038793988006265625 * 1029224374972544270025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P04LogP3 * (q11EdgeS005G002082P04LogY ^ 2)) = N3.frac (725691621959830827254233369553123140679263571683413109181476243485134044321) (1122122451828029886916031717453342866279483514671957727060795933390255957391875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1122122451828029886916031717453342866279483514671957727060795933390255957391875390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1122122451828029886916031717453342866279483514671957727060795933390255957391875390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (725691621959830827254233369553123140679263571683413109181476243485134044321 : Int) * 1122122451828029886916031717453342866279483514671957727060795933390255957391875390625 = (725691621959830827254233369553123140679263571683413109181476243485134044321 : Int) * 1122122451828029886916031717453342866279483514671957727060795933390255957391875390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P04LogP3 * (q11EdgeS005G002082P04LogY ^ 2)) = q11EdgeS005G002082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P04LogY ^ 2) 3 q11EdgeS005G002082P04LogP3 q11EdgeS005G002082P04LogP4 q11EdgeS005G002082P04LogP3_exact hBridge19
theorem q11EdgeS005G002082P04LogP5_exact : (q11EdgeS005G002082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P04LogP5 := by
  have hBridge1 : q11EdgeS005G002082P04LogP5 = N3.frac (3766518774326356575626288193946026797284127027657090665148596704170046489680767225303271839849) (1154915779125362976806198088164697050874275519313386989399271059487331855280938625131610048391152353515625) := by simp only [q11EdgeS005G002082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P04LogP4 = N3.frac (725691621959830827254233369553123140679263571683413109181476243485134044321) (1122122451828029886916031717453342866279483514671957727060795933390255957391875390625) := by simp only [q11EdgeS005G002082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P04LogY = N3.frac (-2278211363) (32081527005) := by simp only [q11EdgeS005G002082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2278211363 : Int) * (-2278211363 : Int) * (1029224374972544270025 : Int) = (5190247014502317769 : Int) * 32081527005 * 32081527005 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) = N3.frac (5190247014502317769) (1029224374972544270025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P04LogY ^ 2) = (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) := pow_two q11EdgeS005G002082P04LogY
  have hBridge10 : (q11EdgeS005G002082P04LogY ^ 2) = N3.frac (5190247014502317769) (1029224374972544270025) := hBridge9.trans hBridge8
  have hInt11 : (1122122451828029886916031717453342866279483514671957727060795933390255957391875390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1154915779125362976806198088164697050874275519313386989399271059487331855280938625131610048391152353515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (725691621959830827254233369553123140679263571683413109181476243485134044321 : Int) * (5190247014502317769 : Int) * (1154915779125362976806198088164697050874275519313386989399271059487331855280938625131610048391152353515625 : Int) = (3766518774326356575626288193946026797284127027657090665148596704170046489680767225303271839849 : Int) * 1122122451828029886916031717453342866279483514671957727060795933390255957391875390625 * 1029224374972544270025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P04LogP4 * (q11EdgeS005G002082P04LogY ^ 2)) = N3.frac (3766518774326356575626288193946026797284127027657090665148596704170046489680767225303271839849) (1154915779125362976806198088164697050874275519313386989399271059487331855280938625131610048391152353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1154915779125362976806198088164697050874275519313386989399271059487331855280938625131610048391152353515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1154915779125362976806198088164697050874275519313386989399271059487331855280938625131610048391152353515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3766518774326356575626288193946026797284127027657090665148596704170046489680767225303271839849 : Int) * 1154915779125362976806198088164697050874275519313386989399271059487331855280938625131610048391152353515625 = (3766518774326356575626288193946026797284127027657090665148596704170046489680767225303271839849 : Int) * 1154915779125362976806198088164697050874275519313386989399271059487331855280938625131610048391152353515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P04LogP4 * (q11EdgeS005G002082P04LogY ^ 2)) = q11EdgeS005G002082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P04LogY ^ 2) 4 q11EdgeS005G002082P04LogP4 q11EdgeS005G002082P04LogP5 q11EdgeS005G002082P04LogP4_exact hBridge19
theorem q11EdgeS005G002082P04LogP6_exact : (q11EdgeS005G002082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P04LogP6 := by
  have hBridge1 : q11EdgeS005G002082P04LogP6 = N3.frac (19549162823514301385759837391498895325101931102119888188360088990056994291226234653682096426029218319879474976881) (1188667470916230700675966015852452056635408259386638206965575131072812375497998160512631416142942302251274031162164258056640625) := by simp only [q11EdgeS005G002082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082P04LogP5 = N3.frac (3766518774326356575626288193946026797284127027657090665148596704170046489680767225303271839849) (1154915779125362976806198088164697050874275519313386989399271059487331855280938625131610048391152353515625) := by simp only [q11EdgeS005G002082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P04LogY = N3.frac (-2278211363) (32081527005) := by simp only [q11EdgeS005G002082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2278211363 : Int) * (-2278211363 : Int) * (1029224374972544270025 : Int) = (5190247014502317769 : Int) * 32081527005 * 32081527005 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) = N3.frac (5190247014502317769) (1029224374972544270025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P04LogY ^ 2) = (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) := pow_two q11EdgeS005G002082P04LogY
  have hBridge10 : (q11EdgeS005G002082P04LogY ^ 2) = N3.frac (5190247014502317769) (1029224374972544270025) := hBridge9.trans hBridge8
  have hInt11 : (1154915779125362976806198088164697050874275519313386989399271059487331855280938625131610048391152353515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1188667470916230700675966015852452056635408259386638206965575131072812375497998160512631416142942302251274031162164258056640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3766518774326356575626288193946026797284127027657090665148596704170046489680767225303271839849 : Int) * (5190247014502317769 : Int) * (1188667470916230700675966015852452056635408259386638206965575131072812375497998160512631416142942302251274031162164258056640625 : Int) = (19549162823514301385759837391498895325101931102119888188360088990056994291226234653682096426029218319879474976881 : Int) * 1154915779125362976806198088164697050874275519313386989399271059487331855280938625131610048391152353515625 * 1029224374972544270025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082P04LogP5 * (q11EdgeS005G002082P04LogY ^ 2)) = N3.frac (19549162823514301385759837391498895325101931102119888188360088990056994291226234653682096426029218319879474976881) (1188667470916230700675966015852452056635408259386638206965575131072812375497998160512631416142942302251274031162164258056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1188667470916230700675966015852452056635408259386638206965575131072812375497998160512631416142942302251274031162164258056640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1188667470916230700675966015852452056635408259386638206965575131072812375497998160512631416142942302251274031162164258056640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19549162823514301385759837391498895325101931102119888188360088990056994291226234653682096426029218319879474976881 : Int) * 1188667470916230700675966015852452056635408259386638206965575131072812375497998160512631416142942302251274031162164258056640625 = (19549162823514301385759837391498895325101931102119888188360088990056994291226234653682096426029218319879474976881 : Int) * 1188667470916230700675966015852452056635408259386638206965575131072812375497998160512631416142942302251274031162164258056640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082P04LogP5 * (q11EdgeS005G002082P04LogY ^ 2)) = q11EdgeS005G002082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P04LogY ^ 2) 5 q11EdgeS005G002082P04LogP5 q11EdgeS005G002082P04LogP6 q11EdgeS005G002082P04LogP5_exact hBridge19
def q11EdgeS005G002082P04LogPositive : QI := ⟨((605700448073 : Rat) / 1099511627776), ((151425112019 : Rat) / 274877906944)⟩
theorem q11EdgeS005G002082P04LogPositive_exact : logPos q11EdgeS005G002082P04LogArgument q11EdgeS005G002082P04LogK = q11EdgeS005G002082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G002082P04LogArgument q11EdgeS005G002082P04LogK q11EdgeS005G002082P04LogDown q11EdgeS005G002082P04LogUp q11EdgeS005G002082P04LogY q11EdgeS005G002082P04LogH0 q11EdgeS005G002082P04LogP6 q11EdgeS005G002082P04LogPositive
    q11EdgeS005G002082P04LogDown_exact q11EdgeS005G002082P04LogUp_exact q11EdgeS005G002082P04LogY_exact q11EdgeS005G002082P04LogH0_exact q11EdgeS005G002082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P04LogDown = N3.frac (14901657821) (17179869184) := by simp only [q11EdgeS005G002082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P04LogUp = N3.frac (953706100545) (1099511627776) := by simp only [q11EdgeS005G002082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P04LogY = N3.frac (-2278211363) (32081527005) := by simp only [q11EdgeS005G002082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G002082P04LogH0 = N3.frac (29692817991593033738139952511947056902125955803189447363788581160895062398552268190064241968073308935804756) (29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375) := by simp only [q11EdgeS005G002082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P04LogP6 = N3.frac (19549162823514301385759837391498895325101931102119888188360088990056994291226234653682096426029218319879474976881) (1188667470916230700675966015852452056635408259386638206965575131072812375497998160512631416142942302251274031162164258056640625) := by simp only [q11EdgeS005G002082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (17179869184 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 17179869184 < (14901657821 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G002082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (32081527005 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-2278211363 : Int) * 1 < (0 : Int) * 32081527005 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G002082P04LogY) = N3.frac (2278211363) (32081527005) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-2278211363) (32081527005))
  have hInt18 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (950987518417114322268104303832100882681851175938345809799661322704616824845199398673621199129146183164441306591796875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-2278211363 : Int) * (29692817991593033738139952511947056902125955803189447363788581160895062398552268190064241968073308935804756 : Int) * (950987518417114322268104303832100882681851175938345809799661322704616824845199398673621199129146183164441306591796875 : Int) = (-67646515347938087933872806296998178288830931368061990625873540330398862406975812140027799751646095634559832668642428 : Int) * 32081527005 * 29642838330884316404692417596227224305773071662376932727914623860174850952210758045044657908706243740234375 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogH0) = N3.frac (-67646515347938087933872806296998178288830931368061990625873540330398862406975812140027799751646095634559832668642428) (950987518417114322268104303832100882681851175938345809799661322704616824845199398673621199129146183164441306591796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (950987518417114322268104303832100882681851175938345809799661322704616824845199398673621199129146183164441306591796875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (950987518417114322268104303832100882681851175938345809799661322704616824845199398673621199129146183164441306591796875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-67646515347938087933872806296998178288830931368061990625873540330398862406975812140027799751646095634559832668642428 : Int) * (950987518417114322268104303832100882681851175938345809799661322704616824845199398673621199129146183164441306591796875 : Int) = (-135293030695876175867745612593996356577661862736123981251747080660797724813951624280055599503292191269119665337284856 : Int) * 1 * 950987518417114322268104303832100882681851175938345809799661322704616824845199398673621199129146183164441306591796875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogH0)) = N3.frac (-135293030695876175867745612593996356577661862736123981251747080660797724813951624280055599503292191269119665337284856) (950987518417114322268104303832100882681851175938345809799661322704616824845199398673621199129146183164441306591796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1188667470916230700675966015852452056635408259386638206965575131072812375497998160512631416142942302251274031162164258056640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (38134267568164107316546075492032698750416639512712478372930877672868844845837228309926309420601196409831120126384184179089905030517578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2278211363 : Int) * (19549162823514301385759837391498895325101931102119888188360088990056994291226234653682096426029218319879474976881 : Int) * (38134267568164107316546075492032698750416639512712478372930877672868844845837228309926309420601196409831120126384184179089905030517578125 : Int) = (44537124881667445010044707934345062931594798570092642659011439072839038411897738991722921867441454146357188682804456498803 : Int) * 32081527005 * 1188667470916230700675966015852452056635408259386638206965575131072812375497998160512631416142942302251274031162164258056640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G002082P04LogY) * q11EdgeS005G002082P04LogP6) = N3.frac (44537124881667445010044707934345062931594798570092642659011439072839038411897738991722921867441454146357188682804456498803) (38134267568164107316546075492032698750416639512712478372930877672868844845837228309926309420601196409831120126384184179089905030517578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (32081527005 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-2278211363 : Int) * (-2278211363 : Int) * (1029224374972544270025 : Int) = (5190247014502317769 : Int) * 32081527005 * 32081527005 := by decide +kernel
  have hBridge37 : (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) = N3.frac (5190247014502317769) (1029224374972544270025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G002082P04LogY ^ 2) = (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogY) := pow_two q11EdgeS005G002082P04LogY
  have hBridge39 : (q11EdgeS005G002082P04LogY ^ 2) = N3.frac (5190247014502317769) (1029224374972544270025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1029224374972544270025 - (5190247014502317769 : Int) * 1) * (1029224374972544270025 : Int) = (1024034127958041952256 : Int) * 1 * 1029224374972544270025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G002082P04LogY ^ 2)) = N3.frac (1024034127958041952256) (1029224374972544270025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (38134267568164107316546075492032698750416639512712478372930877672868844845837228309926309420601196409831120126384184179089905030517578125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1029224374972544270025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (37941961329399429567991005621324201158048594781132813455778949862462039959145921971199434265212273344736195606275676655792947200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1024034127958041952256 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (44537124881667445010044707934345062931594798570092642659011439072839038411897738991722921867441454146357188682804456498803 : Int) * 1029224374972544270025 * (37941961329399429567991005621324201158048594781132813455778949862462039959145921971199434265212273344736195606275676655792947200000000000 : Int) = (44537124881667445010044707934345062931594798570092642659011439072839038411897738991722921867441454146357188682804456498803 : Int) * 38134267568164107316546075492032698750416639512712478372930877672868844845837228309926309420601196409831120126384184179089905030517578125 * (1024034127958041952256 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G002082P04LogY) * q11EdgeS005G002082P04LogP6) / ((1 : Rat) - (q11EdgeS005G002082P04LogY ^ 2))) = N3.frac (44537124881667445010044707934345062931594798570092642659011439072839038411897738991722921867441454146357188682804456498803) (37941961329399429567991005621324201158048594781132813455778949862462039959145921971199434265212273344736195606275676655792947200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (37941961329399429567991005621324201158048594781132813455778949862462039959145921971199434265212273344736195606275676655792947200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (18970980664699714783995502810662100579024297390566406727889474931231019979572960985599717132606136672368097803137838327896473600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (44537124881667445010044707934345062931594798570092642659011439072839038411897738991722921867441454146357188682804456498803 : Int) * (18970980664699714783995502810662100579024297390566406727889474931231019979572960985599717132606136672368097803137838327896473600000000000 : Int) = (44537124881667445010044707934345062931594798570092642659011439072839038411897738991722921867441454146357188682804456498803 : Int) * 1 * 37941961329399429567991005621324201158048594781132813455778949862462039959145921971199434265212273344736195606275676655792947200000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G002082P04LogY) * q11EdgeS005G002082P04LogP6) / ((1 : Rat) - (q11EdgeS005G002082P04LogY ^ 2)))) = N3.frac (44537124881667445010044707934345062931594798570092642659011439072839038411897738991722921867441454146357188682804456498803) (18970980664699714783995502810662100579024297390566406727889474931231019979572960985599717132606136672368097803137838327896473600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G002082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G002082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G002082P04LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G002082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((953706100545 : Int) * 17179869184 - (14901657821 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := by decide +kernel
  have hBridge71 : (q11EdgeS005G002082P04LogUp - q11EdgeS005G002082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (953706100544 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (14901657821 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 17179869184 * (953706100544 : Int) = (1 : Int) * 1099511627776 * (14901657821 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082P04LogUp - q11EdgeS005G002082P04LogDown) / q11EdgeS005G002082P04LogDown) = N3.frac (1) (953706100544) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (950987518417114322268104303832100882681851175938345809799661322704616824845199398673621199129146183164441306591796875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (18970980664699714783995502810662100579024297390566406727889474931231019979572960985599717132606136672368097803137838327896473600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (292153102236375607673530743284196348916974179814722663609497913940957707685423599178235643842134504754468706168322710249605693440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-135293030695876175867745612593996356577661862736123981251747080660797724813951624280055599503292191269119665337284856 : Int) * 18970980664699714783995502810662100579024297390566406727889474931231019979572960985599717132606136672368097803137838327896473600000000000 - (44537124881667445010044707934345062931594798570092642659011439072839038411897738991722921867441454146357188682804456498803 : Int) * 950987518417114322268104303832100882681851175938345809799661322704616824845199398673621199129146183164441306591796875) * (292153102236375607673530743284196348916974179814722663609497913940957707685423599178235643842134504754468706168322710249605693440000000000 : Int) = (-41563404212236334324523225154917514488597469834607595668033251149345397882299884860273545583187111456361306610853720059854055633217232107 : Int) * 950987518417114322268104303832100882681851175938345809799661322704616824845199398673621199129146183164441306591796875 * 18970980664699714783995502810662100579024297390566406727889474931231019979572960985599717132606136672368097803137838327896473600000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P04LogY) * q11EdgeS005G002082P04LogP6) / ((1 : Rat) - (q11EdgeS005G002082P04LogY ^ 2))))) = N3.frac (-41563404212236334324523225154917514488597469834607595668033251149345397882299884860273545583187111456361306610853720059854055633217232107) (292153102236375607673530743284196348916974179814722663609497913940957707685423599178235643842134504754468706168322710249605693440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G002082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (292153102236375607673530743284196348916974179814722663609497913940957707685423599178235643842134504754468706168322710249605693440000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (14265288195135527718434118324423649849461629873765755059057515329148325570577324178624787296979223864964292293375132336406528000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-41563404212236334324523225154917514488597469834607595668033251149345397882299884860273545583187111456361306610853720059854055633217232107 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 292153102236375607673530743284196348916974179814722663609497913940957707685423599178235643842134504754468706168322710249605693440000000000) * (14265288195135527718434118324423649849461629873765755059057515329148325570577324178624787296979223864964292293375132336406528000000000000000000000 : Int) = (7858481196032659706252673071641293696222195136585797903063160484451896444375068921620916233595885264561400655978555135179801921937830293384064801 : Int) * 292153102236375607673530743284196348916974179814722663609497913940957707685423599178235643842134504754468706168322710249605693440000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P04LogY) * q11EdgeS005G002082P04LogP6) / ((1 : Rat) - (q11EdgeS005G002082P04LogY ^ 2))))) + ((q11EdgeS005G002082P04LogK : Rat) * L2.lo)) = N3.frac (7858481196032659706252673071641293696222195136585797903063160484451896444375068921620916233595885264561400655978555135179801921937830293384064801) (14265288195135527718434118324423649849461629873765755059057515329148325570577324178624787296979223864964292293375132336406528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (950987518417114322268104303832100882681851175938345809799661322704616824845199398673621199129146183164441306591796875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (18970980664699714783995502810662100579024297390566406727889474931231019979572960985599717132606136672368097803137838327896473600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1460765511181878038367653716420981744584870899073613318047489569704788538427117995891178219210672523772343530841613551248028467200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-135293030695876175867745612593996356577661862736123981251747080660797724813951624280055599503292191269119665337284856 : Int) * 18970980664699714783995502810662100579024297390566406727889474931231019979572960985599717132606136672368097803137838327896473600000000000 + (44537124881667445010044707934345062931594798570092642659011439072839038411897738991722921867441454146357188682804456498803 : Int) * 950987518417114322268104303832100882681851175938345809799661322704616824845199398673621199129146183164441306591796875) * (1460765511181878038367653716420981744584870899073613318047489569704788538427117995891178219210672523772343530841613551248028467200000000000 : Int) = (-207817021061174812905384348988056025557965460033346512741186461479757501649882207089452295664130831951838947070330061292213126279785344873 : Int) * 950987518417114322268104303832100882681851175938345809799661322704616824845199398673621199129146183164441306591796875 * 18970980664699714783995502810662100579024297390566406727889474931231019979572960985599717132606136672368097803137838327896473600000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P04LogY) * q11EdgeS005G002082P04LogP6) / ((1 : Rat) - (q11EdgeS005G002082P04LogY ^ 2))))) = N3.frac (-207817021061174812905384348988056025557965460033346512741186461479757501649882207089452295664130831951838947070330061292213126279785344873) (1460765511181878038367653716420981744584870899073613318047489569704788538427117995891178219210672523772343530841613551248028467200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1460765511181878038367653716420981744584870899073613318047489569704788538427117995891178219210672523772343530841613551248028467200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (953706100544 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1460765511181878038367653716420981744584870899073613318047489569704788538427117995891178219210672523772343530841613551248028467200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-207817021061174812905384348988056025557965460033346512741186461479757501649882207089452295664130831951838947070330061292213126279785344873 : Int) * 953706100544 + (1 : Int) * 1460765511181878038367653716420981744584870899073613318047489569704788538427117995891178219210672523772343530841613551248028467200000000000) * (1460765511181878038367653716420981744584870899073613318047489569704788538427117995891178219210672523772343530841613551248028467200000000000 : Int) = (-207817021059643140296444710100243008359637064746062281401163584967721933515047545265356736284167556141281952118919623341491897479785344873 : Int) * 1460765511181878038367653716420981744584870899073613318047489569704788538427117995891178219210672523772343530841613551248028467200000000000 * 953706100544 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P04LogY) * q11EdgeS005G002082P04LogP6) / ((1 : Rat) - (q11EdgeS005G002082P04LogY ^ 2))))) + ((q11EdgeS005G002082P04LogUp - q11EdgeS005G002082P04LogDown) / q11EdgeS005G002082P04LogDown)) = N3.frac (-207817021059643140296444710100243008359637064746062281401163584967721933515047545265356736284167556141281952118919623341491897479785344873) (1460765511181878038367653716420981744584870899073613318047489569704788538427117995891178219210672523772343530841613551248028467200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G002082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1460765511181878038367653716420981744584870899073613318047489569704788538427117995891178219210672523772343530841613551248028467200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (14265288195135527718434118324423649849461629873765755059057515329148325570577324178624787296979223864964292293375132336406528000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-207817021059643140296444710100243008359637064746062281401163584967721933515047545265356736284167556141281952118919623341491897479785344873 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1460765511181878038367653716420981744584870899073613318047489569704788538427117995891178219210672523772343530841613551248028467200000000000) * (14265288195135527718434118324423649849461629873765755059057515329148325570577324178624787296979223864964292293375132336406528000000000000000000000 : Int) = (7858481196047684426249081091031200357567096876267406093332570071151883448422914318161109399320446974877960803972301712148070713120861828669690079 : Int) * 1460765511181878038367653716420981744584870899073613318047489569704788538427117995891178219210672523772343530841613551248028467200000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P04LogY) * q11EdgeS005G002082P04LogP6) / ((1 : Rat) - (q11EdgeS005G002082P04LogY ^ 2))))) + ((q11EdgeS005G002082P04LogUp - q11EdgeS005G002082P04LogDown) / q11EdgeS005G002082P04LogDown)) + ((q11EdgeS005G002082P04LogK : Rat) * L2.hi)) = N3.frac (7858481196047684426249081091031200357567096876267406093332570071151883448422914318161109399320446974877960803972301712148070713120861828669690079) (14265288195135527718434118324423649849461629873765755059057515329148325570577324178624787296979223864964292293375132336406528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14265288195135527718434118324423649849461629873765755059057515329148325570577324178624787296979223864964292293375132336406528000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (605700448073 : Int) * 14265288195135527718434118324423649849461629873765755059057515329148325570577324178624787296979223864964292293375132336406528000000000000000000000 ≤ (7858481196032659706252673071641293696222195136585797903063160484451896444375068921620916233595885264561400655978555135179801921937830293384064801 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (7858481196032659706252673071641293696222195136585797903063160484451896444375068921620916233595885264561400655978555135179801921937830293384064801 : Int) * 1099511627776 < ((605700448073 : Int)+1) * 14265288195135527718434118324423649849461629873765755059057515329148325570577324178624787296979223864964292293375132336406528000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P04LogY) * q11EdgeS005G002082P04LogP6) / ((1 : Rat) - (q11EdgeS005G002082P04LogY ^ 2))))) + ((q11EdgeS005G002082P04LogK : Rat) * L2.lo))) = N3.frac (605700448073) 1099511627776 := root129_rdn_cert (605700448073 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14265288195135527718434118324423649849461629873765755059057515329148325570577324178624787296979223864964292293375132336406528000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((605700448076 : Int)-1) * 14265288195135527718434118324423649849461629873765755059057515329148325570577324178624787296979223864964292293375132336406528000000000000000000000 < (7858481196047684426249081091031200357567096876267406093332570071151883448422914318161109399320446974877960803972301712148070713120861828669690079 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (7858481196047684426249081091031200357567096876267406093332570071151883448422914318161109399320446974877960803972301712148070713120861828669690079 : Int) * 1099511627776 ≤ (605700448076 : Int) * 14265288195135527718434118324423649849461629873765755059057515329148325570577324178624787296979223864964292293375132336406528000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P04LogY) * q11EdgeS005G002082P04LogP6) / ((1 : Rat) - (q11EdgeS005G002082P04LogY ^ 2))))) + ((q11EdgeS005G002082P04LogUp - q11EdgeS005G002082P04LogDown) / q11EdgeS005G002082P04LogDown)) + ((q11EdgeS005G002082P04LogK : Rat) * L2.hi))) = N3.frac (605700448076) 1099511627776 := root129_rup_cert (605700448076 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G002082P04LogPositive.lo = N3.frac (605700448073) (1099511627776) := by simp only [q11EdgeS005G002082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G002082P04LogPositive.hi = N3.frac (151425112019) (274877906944) := by simp only [q11EdgeS005G002082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (605700448073 : Int) * 1099511627776 = (605700448073 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G002082P04LogY) * q11EdgeS005G002082P04LogP6) / ((1 : Rat) - (q11EdgeS005G002082P04LogY ^ 2))))) + ((q11EdgeS005G002082P04LogK : Rat) * L2.lo))) = q11EdgeS005G002082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (605700448076 : Int) * 274877906944 = (151425112019 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G002082P04LogY * q11EdgeS005G002082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G002082P04LogY) * q11EdgeS005G002082P04LogP6) / ((1 : Rat) - (q11EdgeS005G002082P04LogY ^ 2))))) + ((q11EdgeS005G002082P04LogUp - q11EdgeS005G002082P04LogDown) / q11EdgeS005G002082P04LogDown)) + ((q11EdgeS005G002082P04LogK : Rat) * L2.hi))) = q11EdgeS005G002082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G002082P04LogValue : QI := ⟨((605700448073 : Rat) / 1099511627776), ((151425112019 : Rat) / 274877906944)⟩
theorem q11EdgeS005G002082P04LogValue_exact : logI q11EdgeS005G002082P04LogArgument = q11EdgeS005G002082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G002082P04LogArgument q11EdgeS005G002082P04LogK q11EdgeS005G002082P04LogPositive q11EdgeS005G002082P04LogValue q11EdgeS005G002082P04LogK_exact q11EdgeS005G002082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P04LogArgument = N3.frac (422326638272154607972956031325734298044441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (243446618006775326481245492220636025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 243446618006775326481245492220636025000000 < (422326638272154607972956031325734298044441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G002082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P04LogPositive.lo = N3.frac (605700448073) (1099511627776) := by simp only [q11EdgeS005G002082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G002082P04LogPositive.hi = N3.frac (151425112019) (274877906944) := by simp only [q11EdgeS005G002082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G002082P04LogValue.lo = N3.frac (605700448073) (1099511627776) := by simp only [q11EdgeS005G002082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G002082P04LogValue.hi = N3.frac (151425112019) (274877906944) := by simp only [q11EdgeS005G002082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (605700448073 : Int) * 1099511627776 = (605700448073 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082P04LogPositive.lo = q11EdgeS005G002082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (151425112019 : Int) * 274877906944 = (151425112019 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G002082P04LogPositive.hi = q11EdgeS005G002082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G002082P04AtanMagnitude : Rat := ((354776030367800617979 : Rat) / 544481961637500000000)
def q11EdgeS005G002082P04AtanReduced : Rat := ((354776030367800617979 : Rat) / 544481961637500000000)
def q11EdgeS005G002082P04AtanRatio : Rat := ((-214341763441297528084 : Rat) / 3242255937653401853937)
def q11EdgeS005G002082P04AtanDown : Rat := ((-18171858249 : Rat) / 274877906944)
def q11EdgeS005G002082P04AtanUp : Rat := ((-72687432995 : Rat) / 1099511627776)
def q11EdgeS005G002082P04AtanIndex : Nat := 3
theorem q11EdgeS005G002082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G002082P04AtanArgument = q11EdgeS005G002082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G002082P04AtanArgument = N3.frac (354776030367800617979) (544481961637500000000) := by simp only [q11EdgeS005G002082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 544481961637500000000 ≤ (354776030367800617979 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G002082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P04AtanMagnitude = N3.frac (354776030367800617979) (544481961637500000000) := by simp only [q11EdgeS005G002082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (354776030367800617979 : Int) * 544481961637500000000 = (354776030367800617979 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P04AtanArgument = q11EdgeS005G002082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G002082P04AtanMagnitude = q11EdgeS005G002082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G002082P04AtanMagnitude = N3.frac (354776030367800617979) (544481961637500000000) := by simp only [q11EdgeS005G002082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (354776030367800617979 : Int) * 1 ≤ (1 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G002082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082P04AtanReduced = N3.frac (354776030367800617979) (544481961637500000000) := by simp only [q11EdgeS005G002082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (354776030367800617979 : Int) * 544481961637500000000 = (354776030367800617979 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P04AtanMagnitude = q11EdgeS005G002082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082P04AtanIndex_exact : atIdx q11EdgeS005G002082P04AtanReduced = q11EdgeS005G002082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G002082P04AtanReduced = N3.frac (354776030367800617979) (544481961637500000000) := by simp only [q11EdgeS005G002082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 544481961637500000000 ≤ (354776030367800617979 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 544481961637500000000 ≤ (354776030367800617979 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 544481961637500000000 ≤ (354776030367800617979 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G002082P04AtanIndex]
theorem q11EdgeS005G002082P04AtanRatio_exact : (q11EdgeS005G002082P04AtanReduced - (q11EdgeS005G002082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G002082P04AtanReduced * ((q11EdgeS005G002082P04AtanIndex : Rat) / 4)) = q11EdgeS005G002082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G002082P04AtanReduced = N3.frac (354776030367800617979) (544481961637500000000) := by simp only [q11EdgeS005G002082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G002082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G002082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G002082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G002082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((354776030367800617979 : Int) * 4 - (3 : Int) * 544481961637500000000) * (544481961637500000000 : Int) = (-53585440860324382021 : Int) * 544481961637500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G002082P04AtanReduced - ((q11EdgeS005G002082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-53585440860324382021) (544481961637500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (725975948850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (354776030367800617979 : Int) * (3 : Int) * (725975948850000000000 : Int) = (354776030367800617979 : Int) * 544481961637500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082P04AtanReduced * ((q11EdgeS005G002082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (354776030367800617979) (725975948850000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (725975948850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (725975948850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 725975948850000000000 + (354776030367800617979 : Int) * 1) * (725975948850000000000 : Int) = (1080751979217800617979 : Int) * 1 * 725975948850000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G002082P04AtanReduced * ((q11EdgeS005G002082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1080751979217800617979) (725975948850000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (725975948850000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3242255937653401853937 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1080751979217800617979 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-53585440860324382021 : Int) * 725975948850000000000 * (3242255937653401853937 : Int) = (-214341763441297528084 : Int) * 544481961637500000000 * (1080751979217800617979 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G002082P04AtanReduced - ((q11EdgeS005G002082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P04AtanReduced * ((q11EdgeS005G002082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-214341763441297528084) (3242255937653401853937) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G002082P04AtanRatio = N3.frac (-214341763441297528084) (3242255937653401853937) := by simp only [q11EdgeS005G002082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3242255937653401853937 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3242255937653401853937 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-214341763441297528084 : Int) * 3242255937653401853937 = (-214341763441297528084 : Int) * 3242255937653401853937 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G002082P04AtanReduced - ((q11EdgeS005G002082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082P04AtanReduced * ((q11EdgeS005G002082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G002082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G002082P04AtanDown_exact : rdn q11EdgeS005G002082P04AtanRatio = q11EdgeS005G002082P04AtanDown := by
  have hBridge1 : q11EdgeS005G002082P04AtanRatio = N3.frac (-214341763441297528084) (3242255937653401853937) := by simp only [q11EdgeS005G002082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3242255937653401853937 : Nat) := by decide +kernel
  have hInt3 : (-72687432996 : Int) * 3242255937653401853937 ≤ (-214341763441297528084 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-214341763441297528084 : Int) * 1099511627776 < ((-72687432996 : Int)+1) * 3242255937653401853937 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G002082P04AtanRatio) = N3.frac (-72687432996) 1099511627776 := root129_rdn_cert (-72687432996 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P04AtanDown = N3.frac (-18171858249) (274877906944) := by simp only [q11EdgeS005G002082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-72687432996 : Int) * 274877906944 = (-18171858249 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G002082P04AtanRatio) = q11EdgeS005G002082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G002082P04AtanUp_exact : rup q11EdgeS005G002082P04AtanRatio = q11EdgeS005G002082P04AtanUp := by
  have hBridge1 : q11EdgeS005G002082P04AtanRatio = N3.frac (-214341763441297528084) (3242255937653401853937) := by simp only [q11EdgeS005G002082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3242255937653401853937 : Nat) := by decide +kernel
  have hInt3 : ((-72687432995 : Int)-1) * 3242255937653401853937 < (-214341763441297528084 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-214341763441297528084 : Int) * 1099511627776 ≤ (-72687432995 : Int) * 3242255937653401853937 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G002082P04AtanRatio) = N3.frac (-72687432995) 1099511627776 := root129_rup_cert (-72687432995 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082P04AtanUp = N3.frac (-72687432995) (1099511627776) := by simp only [q11EdgeS005G002082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-72687432995 : Int) * 1099511627776 = (-72687432995 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G002082P04AtanRatio) = q11EdgeS005G002082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G002082P04AtanH0 : Rat := ((946733183803144252668509080535735766036036027447702230640600179933732220670028523960150674592354173895783146868072877 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G002082P04AtanH1 : Rat := ((12515339909003806603616129727119278054103987597446114604427072079869060897790416556909120500649 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G002082P04AtanH2 : Rat := ((33111319340805797706168126385480976512864701864572800228540713552509837 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G002082P04AtanH3 : Rat := ((62586196833716790797862793938622308979560074855 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G002082P04AtanH4 : Rat := ((828164553095061813496487 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G002082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082P04AtanP1 : Rat := ((330216432221749346001 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G002082P04AtanP2 : Rat := ((109042892109261179718740149315871214692001 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G002082P04AtanP3 : Rat := ((36007754791461370934119405680162586721554078587924684396038001 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G002082P04AtanP4 : Rat := ((11890352319551974051664350349359671233501023511205151183212199967298188397293384001 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G002082P04AtanP5 : Rat := ((3926389720822054560479309045248595994956789817371501968914777942291361125770826586067998692745906730001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G002082P04AtanP6 : Rat := ((1296558405122009316608145213630744204340361006011485034912559674637691015782795453973911340164979851217045336679466236076001 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G002082P04AtanH6_exact : hsum (-q11EdgeS005G002082P04AtanDown ^ 2) 6 0 = q11EdgeS005G002082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G002082P04AtanDown = N3.frac (-18171858249) (274877906944) := by simp only [q11EdgeS005G002082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18171858249 : Int) * (-18171858249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (330216432221749346001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P04AtanDown ^ 2) = (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) := pow_two q11EdgeS005G002082P04AtanDown
  have hBridge8 : (q11EdgeS005G002082P04AtanDown ^ 2) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P04AtanDown ^ 2)) = N3.frac (-330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G002082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G002082P04AtanH5_exact : hsum (-q11EdgeS005G002082P04AtanDown ^ 2) 5 1 = q11EdgeS005G002082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G002082P04AtanDown = N3.frac (-18171858249) (274877906944) := by simp only [q11EdgeS005G002082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18171858249 : Int) * (-18171858249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (330216432221749346001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P04AtanDown ^ 2) = (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) := pow_two q11EdgeS005G002082P04AtanDown
  have hBridge8 : (q11EdgeS005G002082P04AtanDown ^ 2) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P04AtanDown ^ 2)) = N3.frac (-330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-330216432221749346001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH6)) = q11EdgeS005G002082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P04AtanDown ^ 2) 5 0 q11EdgeS005G002082P04AtanH6 q11EdgeS005G002082P04AtanH5 q11EdgeS005G002082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_306b6607f5415f88 : q11EdgeS005G002082P04AtanH4 = N3.frac (828164553095061813496487) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P04AtanH4_exact : hsum (-q11EdgeS005G002082P04AtanDown ^ 2) 4 2 = q11EdgeS005G002082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G002082P04AtanDown = N3.frac (-18171858249) (274877906944) := by simp only [q11EdgeS005G002082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18171858249 : Int) * (-18171858249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (330216432221749346001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P04AtanDown ^ 2) = (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) := pow_two q11EdgeS005G002082P04AtanDown
  have hBridge8 : (q11EdgeS005G002082P04AtanDown ^ 2) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P04AtanDown ^ 2)) = N3.frac (-330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P04AtanH4 = N3.frac (828164553095061813496487) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_306b6607f5415f88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-330216432221749346001 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-330216432221749346001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH5) = N3.frac (-330216432221749346001) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-330216432221749346001 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828164553095061813496487 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH5)) = N3.frac (828164553095061813496487) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828164553095061813496487 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828164553095061813496487 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH5)) = q11EdgeS005G002082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P04AtanDown ^ 2) 4 1 q11EdgeS005G002082P04AtanH5 q11EdgeS005G002082P04AtanH4 q11EdgeS005G002082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6195770076aad092 : q11EdgeS005G002082P04AtanH3 = N3.frac (62586196833716790797862793938622308979560074855) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P04AtanH3_exact : hsum (-q11EdgeS005G002082P04AtanDown ^ 2) 3 3 = q11EdgeS005G002082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G002082P04AtanDown = N3.frac (-18171858249) (274877906944) := by simp only [q11EdgeS005G002082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18171858249 : Int) * (-18171858249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (330216432221749346001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P04AtanDown ^ 2) = (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) := pow_two q11EdgeS005G002082P04AtanDown
  have hBridge8 : (q11EdgeS005G002082P04AtanDown ^ 2) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P04AtanDown ^ 2)) = N3.frac (-330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P04AtanH3 = N3.frac (62586196833716790797862793938622308979560074855) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6195770076aad092
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P04AtanH4 = N3.frac (828164553095061813496487) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_306b6607f5415f88
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-330216432221749346001 : Int) * (828164553095061813496487 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-30385949335063424100255531022211003040110943 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH4) = N3.frac (-30385949335063424100255531022211003040110943) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-30385949335063424100255531022211003040110943 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62586196833716790797862793938622308979560074855 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH4)) = N3.frac (62586196833716790797862793938622308979560074855) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62586196833716790797862793938622308979560074855 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62586196833716790797862793938622308979560074855 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH4)) = q11EdgeS005G002082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P04AtanDown ^ 2) 3 2 q11EdgeS005G002082P04AtanH4 q11EdgeS005G002082P04AtanH3 q11EdgeS005G002082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_60e69a59fcfcda40 : q11EdgeS005G002082P04AtanH2 = N3.frac (33111319340805797706168126385480976512864701864572800228540713552509837) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P04AtanH2_exact : hsum (-q11EdgeS005G002082P04AtanDown ^ 2) 2 4 = q11EdgeS005G002082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G002082P04AtanDown = N3.frac (-18171858249) (274877906944) := by simp only [q11EdgeS005G002082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18171858249 : Int) * (-18171858249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (330216432221749346001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P04AtanDown ^ 2) = (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) := pow_two q11EdgeS005G002082P04AtanDown
  have hBridge8 : (q11EdgeS005G002082P04AtanDown ^ 2) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P04AtanDown ^ 2)) = N3.frac (-330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P04AtanH2 = N3.frac (33111319340805797706168126385480976512864701864572800228540713552509837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_60e69a59fcfcda40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P04AtanH3 = N3.frac (62586196833716790797862793938622308979560074855) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6195770076aad092
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-330216432221749346001 : Int) * (62586196833716790797862793938622308979560074855 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-20666990624758104172327240345441695411252012799437013635786854904855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH3) = N3.frac (-20666990624758104172327240345441695411252012799437013635786854904855) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-20666990624758104172327240345441695411252012799437013635786854904855 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33111319340805797706168126385480976512864701864572800228540713552509837 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH3)) = N3.frac (33111319340805797706168126385480976512864701864572800228540713552509837) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33111319340805797706168126385480976512864701864572800228540713552509837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33111319340805797706168126385480976512864701864572800228540713552509837 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH3)) = q11EdgeS005G002082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P04AtanDown ^ 2) 2 3 q11EdgeS005G002082P04AtanH3 q11EdgeS005G002082P04AtanH2 q11EdgeS005G002082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ba17c83fe9f7b432 : q11EdgeS005G002082P04AtanH1 = N3.frac (12515339909003806603616129727119278054103987597446114604427072079869060897790416556909120500649) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P04AtanH1_exact : hsum (-q11EdgeS005G002082P04AtanDown ^ 2) 1 5 = q11EdgeS005G002082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G002082P04AtanDown = N3.frac (-18171858249) (274877906944) := by simp only [q11EdgeS005G002082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18171858249 : Int) * (-18171858249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (330216432221749346001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P04AtanDown ^ 2) = (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) := pow_two q11EdgeS005G002082P04AtanDown
  have hBridge8 : (q11EdgeS005G002082P04AtanDown ^ 2) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P04AtanDown ^ 2)) = N3.frac (-330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P04AtanH1 = N3.frac (12515339909003806603616129727119278054103987597446114604427072079869060897790416556909120500649) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ba17c83fe9f7b432
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P04AtanH2 = N3.frac (33111319340805797706168126385480976512864701864572800228540713552509837) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_60e69a59fcfcda40
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-330216432221749346001 : Int) * (33111319340805797706168126385480976512864701864572800228540713552509837 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-10933901738875895932498571160830472657685902512017566497184362717975969583912517726869111837 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH2) = N3.frac (-10933901738875895932498571160830472657685902512017566497184362717975969583912517726869111837) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-10933901738875895932498571160830472657685902512017566497184362717975969583912517726869111837 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12515339909003806603616129727119278054103987597446114604427072079869060897790416556909120500649 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH2)) = N3.frac (12515339909003806603616129727119278054103987597446114604427072079869060897790416556909120500649) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12515339909003806603616129727119278054103987597446114604427072079869060897790416556909120500649 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12515339909003806603616129727119278054103987597446114604427072079869060897790416556909120500649 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH2)) = q11EdgeS005G002082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P04AtanDown ^ 2) 1 4 q11EdgeS005G002082P04AtanH2 q11EdgeS005G002082P04AtanH1 q11EdgeS005G002082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3662f020a89462f9 : q11EdgeS005G002082P04AtanH0 = N3.frac (946733183803144252668509080535735766036036027447702230640600179933732220670028523960150674592354173895783146868072877) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P04AtanH0_exact : hsum (-q11EdgeS005G002082P04AtanDown ^ 2) 0 6 = q11EdgeS005G002082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G002082P04AtanDown = N3.frac (-18171858249) (274877906944) := by simp only [q11EdgeS005G002082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-18171858249 : Int) * (-18171858249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (330216432221749346001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082P04AtanDown ^ 2) = (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) := pow_two q11EdgeS005G002082P04AtanDown
  have hBridge8 : (q11EdgeS005G002082P04AtanDown ^ 2) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082P04AtanDown ^ 2)) = N3.frac (-330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082P04AtanH0 = N3.frac (946733183803144252668509080535735766036036027447702230640600179933732220670028523960150674592354173895783146868072877) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3662f020a89462f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082P04AtanH1 = N3.frac (12515339909003806603616129727119278054103987597446114604427072079869060897790416556909120500649) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ba17c83fe9f7b432
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-330216432221749346001 : Int) * (12515339909003806603616129727119278054103987597446114604427072079869060897790416556909120500649 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1377590297597903376955321873969941148695198747872579806905630105930459456623106377005107165814108711126339148684883 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH1) = N3.frac (-1377590297597903376955321873969941148695198747872579806905630105930459456623106377005107165814108711126339148684883) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1377590297597903376955321873969941148695198747872579806905630105930459456623106377005107165814108711126339148684883 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946733183803144252668509080535735766036036027447702230640600179933732220670028523960150674592354173895783146868072877 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH1)) = N3.frac (946733183803144252668509080535735766036036027447702230640600179933732220670028523960150674592354173895783146868072877) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946733183803144252668509080535735766036036027447702230640600179933732220670028523960150674592354173895783146868072877 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946733183803144252668509080535735766036036027447702230640600179933732220670028523960150674592354173895783146868072877 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082P04AtanDown ^ 2)) * q11EdgeS005G002082P04AtanH1)) = q11EdgeS005G002082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082P04AtanDown ^ 2) 0 5 q11EdgeS005G002082P04AtanH1 q11EdgeS005G002082P04AtanH0 q11EdgeS005G002082P04AtanH1_exact hBridge33
theorem q11EdgeS005G002082P04AtanP0_exact : (q11EdgeS005G002082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G002082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G002082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_189e0210ab49413f : q11EdgeS005G002082P04AtanP1 = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P04AtanP1_exact : (q11EdgeS005G002082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G002082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G002082P04AtanP1 = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_189e0210ab49413f
  have hBridge2 : q11EdgeS005G002082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082P04AtanDown = N3.frac (-18171858249) (274877906944) := by simp only [q11EdgeS005G002082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18171858249 : Int) * (-18171858249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (330216432221749346001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P04AtanDown ^ 2) = (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) := pow_two q11EdgeS005G002082P04AtanDown
  have hBridge10 : (q11EdgeS005G002082P04AtanDown ^ 2) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (330216432221749346001 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (330216432221749346001 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P04AtanP0 * (q11EdgeS005G002082P04AtanDown ^ 2)) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (330216432221749346001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (330216432221749346001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P04AtanP0 * (q11EdgeS005G002082P04AtanDown ^ 2)) = q11EdgeS005G002082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P04AtanDown ^ 2) 0 q11EdgeS005G002082P04AtanP0 q11EdgeS005G002082P04AtanP1 q11EdgeS005G002082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cae22738aa2ed21f : q11EdgeS005G002082P04AtanP2 = N3.frac (109042892109261179718740149315871214692001) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P04AtanP2_exact : (q11EdgeS005G002082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G002082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G002082P04AtanP2 = N3.frac (109042892109261179718740149315871214692001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cae22738aa2ed21f
  have hBridge2 : q11EdgeS005G002082P04AtanP1 = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_189e0210ab49413f
  have hBridge3 : q11EdgeS005G002082P04AtanDown = N3.frac (-18171858249) (274877906944) := by simp only [q11EdgeS005G002082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18171858249 : Int) * (-18171858249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (330216432221749346001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P04AtanDown ^ 2) = (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) := pow_two q11EdgeS005G002082P04AtanDown
  have hBridge10 : (q11EdgeS005G002082P04AtanDown ^ 2) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (330216432221749346001 : Int) * (330216432221749346001 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (109042892109261179718740149315871214692001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P04AtanP1 * (q11EdgeS005G002082P04AtanDown ^ 2)) = N3.frac (109042892109261179718740149315871214692001) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109042892109261179718740149315871214692001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (109042892109261179718740149315871214692001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P04AtanP1 * (q11EdgeS005G002082P04AtanDown ^ 2)) = q11EdgeS005G002082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P04AtanDown ^ 2) 1 q11EdgeS005G002082P04AtanP1 q11EdgeS005G002082P04AtanP2 q11EdgeS005G002082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0789c6620e2f9b29 : q11EdgeS005G002082P04AtanP3 = N3.frac (36007754791461370934119405680162586721554078587924684396038001) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P04AtanP3_exact : (q11EdgeS005G002082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G002082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G002082P04AtanP3 = N3.frac (36007754791461370934119405680162586721554078587924684396038001) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0789c6620e2f9b29
  have hBridge2 : q11EdgeS005G002082P04AtanP2 = N3.frac (109042892109261179718740149315871214692001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cae22738aa2ed21f
  have hBridge3 : q11EdgeS005G002082P04AtanDown = N3.frac (-18171858249) (274877906944) := by simp only [q11EdgeS005G002082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18171858249 : Int) * (-18171858249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (330216432221749346001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P04AtanDown ^ 2) = (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) := pow_two q11EdgeS005G002082P04AtanDown
  have hBridge10 : (q11EdgeS005G002082P04AtanDown ^ 2) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109042892109261179718740149315871214692001 : Int) * (330216432221749346001 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (36007754791461370934119405680162586721554078587924684396038001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P04AtanP2 * (q11EdgeS005G002082P04AtanDown ^ 2)) = N3.frac (36007754791461370934119405680162586721554078587924684396038001) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36007754791461370934119405680162586721554078587924684396038001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (36007754791461370934119405680162586721554078587924684396038001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P04AtanP2 * (q11EdgeS005G002082P04AtanDown ^ 2)) = q11EdgeS005G002082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P04AtanDown ^ 2) 2 q11EdgeS005G002082P04AtanP2 q11EdgeS005G002082P04AtanP3 q11EdgeS005G002082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_faf1770dbc108958 : q11EdgeS005G002082P04AtanP4 = N3.frac (11890352319551974051664350349359671233501023511205151183212199967298188397293384001) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P04AtanP4_exact : (q11EdgeS005G002082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G002082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G002082P04AtanP4 = N3.frac (11890352319551974051664350349359671233501023511205151183212199967298188397293384001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_faf1770dbc108958
  have hBridge2 : q11EdgeS005G002082P04AtanP3 = N3.frac (36007754791461370934119405680162586721554078587924684396038001) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0789c6620e2f9b29
  have hBridge3 : q11EdgeS005G002082P04AtanDown = N3.frac (-18171858249) (274877906944) := by simp only [q11EdgeS005G002082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18171858249 : Int) * (-18171858249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (330216432221749346001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P04AtanDown ^ 2) = (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) := pow_two q11EdgeS005G002082P04AtanDown
  have hBridge10 : (q11EdgeS005G002082P04AtanDown ^ 2) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36007754791461370934119405680162586721554078587924684396038001 : Int) * (330216432221749346001 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (11890352319551974051664350349359671233501023511205151183212199967298188397293384001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P04AtanP3 * (q11EdgeS005G002082P04AtanDown ^ 2)) = N3.frac (11890352319551974051664350349359671233501023511205151183212199967298188397293384001) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11890352319551974051664350349359671233501023511205151183212199967298188397293384001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (11890352319551974051664350349359671233501023511205151183212199967298188397293384001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P04AtanP3 * (q11EdgeS005G002082P04AtanDown ^ 2)) = q11EdgeS005G002082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P04AtanDown ^ 2) 3 q11EdgeS005G002082P04AtanP3 q11EdgeS005G002082P04AtanP4 q11EdgeS005G002082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e2067715dd60433a : q11EdgeS005G002082P04AtanP5 = N3.frac (3926389720822054560479309045248595994956789817371501968914777942291361125770826586067998692745906730001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P04AtanP5_exact : (q11EdgeS005G002082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G002082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G002082P04AtanP5 = N3.frac (3926389720822054560479309045248595994956789817371501968914777942291361125770826586067998692745906730001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e2067715dd60433a
  have hBridge2 : q11EdgeS005G002082P04AtanP4 = N3.frac (11890352319551974051664350349359671233501023511205151183212199967298188397293384001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_faf1770dbc108958
  have hBridge3 : q11EdgeS005G002082P04AtanDown = N3.frac (-18171858249) (274877906944) := by simp only [q11EdgeS005G002082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18171858249 : Int) * (-18171858249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (330216432221749346001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P04AtanDown ^ 2) = (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) := pow_two q11EdgeS005G002082P04AtanDown
  have hBridge10 : (q11EdgeS005G002082P04AtanDown ^ 2) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11890352319551974051664350349359671233501023511205151183212199967298188397293384001 : Int) * (330216432221749346001 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3926389720822054560479309045248595994956789817371501968914777942291361125770826586067998692745906730001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P04AtanP4 * (q11EdgeS005G002082P04AtanDown ^ 2)) = N3.frac (3926389720822054560479309045248595994956789817371501968914777942291361125770826586067998692745906730001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3926389720822054560479309045248595994956789817371501968914777942291361125770826586067998692745906730001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3926389720822054560479309045248595994956789817371501968914777942291361125770826586067998692745906730001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P04AtanP4 * (q11EdgeS005G002082P04AtanDown ^ 2)) = q11EdgeS005G002082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P04AtanDown ^ 2) 4 q11EdgeS005G002082P04AtanP4 q11EdgeS005G002082P04AtanP5 q11EdgeS005G002082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_68d84da7144610e0 : q11EdgeS005G002082P04AtanP6 = N3.frac (1296558405122009316608145213630744204340361006011485034912559674637691015782795453973911340164979851217045336679466236076001) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P04AtanP6_exact : (q11EdgeS005G002082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G002082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G002082P04AtanP6 = N3.frac (1296558405122009316608145213630744204340361006011485034912559674637691015782795453973911340164979851217045336679466236076001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_68d84da7144610e0
  have hBridge2 : q11EdgeS005G002082P04AtanP5 = N3.frac (3926389720822054560479309045248595994956789817371501968914777942291361125770826586067998692745906730001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e2067715dd60433a
  have hBridge3 : q11EdgeS005G002082P04AtanDown = N3.frac (-18171858249) (274877906944) := by simp only [q11EdgeS005G002082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-18171858249 : Int) * (-18171858249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (330216432221749346001 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082P04AtanDown ^ 2) = (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanDown) := pow_two q11EdgeS005G002082P04AtanDown
  have hBridge10 : (q11EdgeS005G002082P04AtanDown ^ 2) = N3.frac (330216432221749346001) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3926389720822054560479309045248595994956789817371501968914777942291361125770826586067998692745906730001 : Int) * (330216432221749346001 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1296558405122009316608145213630744204340361006011485034912559674637691015782795453973911340164979851217045336679466236076001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082P04AtanP5 * (q11EdgeS005G002082P04AtanDown ^ 2)) = N3.frac (1296558405122009316608145213630744204340361006011485034912559674637691015782795453973911340164979851217045336679466236076001) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1296558405122009316608145213630744204340361006011485034912559674637691015782795453973911340164979851217045336679466236076001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1296558405122009316608145213630744204340361006011485034912559674637691015782795453973911340164979851217045336679466236076001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082P04AtanP5 * (q11EdgeS005G002082P04AtanDown ^ 2)) = q11EdgeS005G002082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082P04AtanDown ^ 2) 5 q11EdgeS005G002082P04AtanP5 q11EdgeS005G002082P04AtanP6 q11EdgeS005G002082P04AtanP5_exact hBridge19
def q11EdgeS005G002082P04AtanSeries : QI := ⟨((-16898570306924675022250829702821254822077220584573854355321971234628130064217701066621358061223585403416670967404707573451690660521264802584526936572329 : Rat) / (5005 * 2 ^ 494)), ((-16898570306691835900210287845105479795290783274735837523141931453196714403411260392198064409772552702901162691926003824442118604185185963902523747630679 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G002082P04AtanShifted : QI := ⟨((14098250987021247697216368045276557005408398236724972350204511740120758138637070203715435565187475590229606805675317670443405271801134693910700918982333956799820654759 : Rat) / (477313995361328125 * 2 ^ 494)), ((14098250987043452966295245611861993158483121722227953314114684380581571395084051747704038834263631444961678110656323145730772376479836279190179553073469453285399533401 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G002082P04AtanPositive : QI := ⟨((14098250987021247697216368045276557005408398236724972350204511740120758138637070203715435565187475590229606805675317670443405271801134693910700918982333956799820654759 : Rat) / (477313995361328125 * 2 ^ 494)), ((14098250987043452966295245611861993158483121722227953314114684380581571395084051747704038834263631444961678110656323145730772376479836279190179553073469453285399533401 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G002082P04AtanValue : QI := ⟨((634955132325 : Rat) / 1099511627776), ((634955132327 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2037dcd61c41c9ca : q11EdgeS005G002082P04AtanSeries.lo = N3.frac (-16898570306924675022250829702821254822077220584573854355321971234628130064217701066621358061223585403416670967404707573451690660521264802584526936572329) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c2c6a259ad13b51 : q11EdgeS005G002082P04AtanSeries.hi = N3.frac (-16898570306691835900210287845105479795290783274735837523141931453196714403411260392198064409772552702901162691926003824442118604185185963902523747630679) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P04AtanSeries_exact : atser q11EdgeS005G002082P04AtanRatio = q11EdgeS005G002082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G002082P04AtanRatio q11EdgeS005G002082P04AtanDown q11EdgeS005G002082P04AtanUp q11EdgeS005G002082P04AtanH0 q11EdgeS005G002082P04AtanP6 q11EdgeS005G002082P04AtanSeries
    q11EdgeS005G002082P04AtanDown_exact q11EdgeS005G002082P04AtanUp_exact q11EdgeS005G002082P04AtanH0_exact q11EdgeS005G002082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P04AtanDown = N3.frac (-18171858249) (274877906944) := by simp only [q11EdgeS005G002082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082P04AtanUp = N3.frac (-72687432995) (1099511627776) := by simp only [q11EdgeS005G002082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082P04AtanH0 = N3.frac (946733183803144252668509080535735766036036027447702230640600179933732220670028523960150674592354173895783146868072877) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3662f020a89462f9
  have hBridge7 : q11EdgeS005G002082P04AtanP6 = N3.frac (1296558405122009316608145213630744204340361006011485034912559674637691015782795453973911340164979851217045336679466236076001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_68d84da7144610e0
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-18171858249 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-18171858249 : Int) * (946733183803144252668509080535735766036036027447702230640600179933732220670028523960150674592354173895783146868072877 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-17203901215695200079991186997664715319326275316636718195962090934039676127539746140190558183373985907237667443729768624645612373 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanH0) = N3.frac (-17203901215695200079991186997664715319326275316636718195962090934039676127539746140190558183373985907237667443729768624645612373) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G002082P04AtanDown) = N3.frac (18171858249) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-18171858249) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (18171858249 : Int) * (1296558405122009316608145213630744204340361006011485034912559674637691015782795453973911340164979851217045336679466236076001 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (23560875549426668851460576300905706309651330750727742920415850517269681571465780762575520617571634130257257990745740790954660162782249 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G002082P04AtanDown) * q11EdgeS005G002082P04AtanP6) = N3.frac (23560875549426668851460576300905706309651330750727742920415850517269681571465780762575520617571634130257257990745740790954660162782249) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (23560875549426668851460576300905706309651330750727742920415850517269681571465780762575520617571634130257257990745740790954660162782249 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (23560875549426668851460576300905706309651330750727742920415850517269681571465780762575520617571634130257257990745740790954660162782249 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G002082P04AtanDown) * q11EdgeS005G002082P04AtanP6) / (13 : Rat)) = N3.frac (23560875549426668851460576300905706309651330750727742920415850517269681571465780762575520617571634130257257990745740790954660162782249) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-17203901215695200079991186997664715319326275316636718195962090934039676127539746140190558183373985907237667443729768624645612373 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (23560875549426668851460576300905706309651330750727742920415850517269681571465780762575520617571634130257257990745740790954660162782249 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-16898570306924675022250829702821254822077220584573854355321971234628130064217701066621358061223585403416670967404707573451690660521264802584526936572329 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanH0) - (((-q11EdgeS005G002082P04AtanDown) * q11EdgeS005G002082P04AtanP6) / (13 : Rat))) = N3.frac (-16898570306924675022250829702821254822077220584573854355321971234628130064217701066621358061223585403416670967404707573451690660521264802584526936572329) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-17203901215695200079991186997664715319326275316636718195962090934039676127539746140190558183373985907237667443729768624645612373 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (23560875549426668851460576300905706309651330750727742920415850517269681571465780762575520617571634130257257990745740790954660162782249 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-16898570306924656880376656644286239197433468887179995923797293174266081344012802768966548032572398220265795437246427275363037786300855767496201594240599 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanH0) + (((-q11EdgeS005G002082P04AtanDown) * q11EdgeS005G002082P04AtanP6) / (13 : Rat))) = N3.frac (-16898570306924656880376656644286239197433468887179995923797293174266081344012802768966548032572398220265795437246427275363037786300855767496201594240599) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-72687432995 : Int) * 274877906944 - (-18171858249 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G002082P04AtanUp - q11EdgeS005G002082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-16898570306924656880376656644286239197433468887179995923797293174266081344012802768966548032572398220265795437246427275363037786300855767496201594240599 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-16898570306691835900210287845105479795290783274735837523141931453196714403411260392198064409772552702901162691926003824442118604185185963902523747630679 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanH0) + (((-q11EdgeS005G002082P04AtanDown) * q11EdgeS005G002082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P04AtanUp - q11EdgeS005G002082P04AtanDown)) = N3.frac (-16898570306691835900210287845105479795290783274735837523141931453196714403411260392198064409772552702901162691926003824442118604185185963902523747630679) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G002082P04AtanSeries.lo = N3.frac (-16898570306924675022250829702821254822077220584573854355321971234628130064217701066621358061223585403416670967404707573451690660521264802584526936572329) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2037dcd61c41c9ca
  have hBridge53 : q11EdgeS005G002082P04AtanSeries.hi = N3.frac (-16898570306691835900210287845105479795290783274735837523141931453196714403411260392198064409772552702901162691926003824442118604185185963902523747630679) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5c2c6a259ad13b51
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-16898570306924675022250829702821254822077220584573854355321971234628130064217701066621358061223585403416670967404707573451690660521264802584526936572329 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-16898570306924675022250829702821254822077220584573854355321971234628130064217701066621358061223585403416670967404707573451690660521264802584526936572329 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanH0) - (((-q11EdgeS005G002082P04AtanDown) * q11EdgeS005G002082P04AtanP6) / (13 : Rat))) = q11EdgeS005G002082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-16898570306691835900210287845105479795290783274735837523141931453196714403411260392198064409772552702901162691926003824442118604185185963902523747630679 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-16898570306691835900210287845105479795290783274735837523141931453196714403411260392198064409772552702901162691926003824442118604185185963902523747630679 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G002082P04AtanDown * q11EdgeS005G002082P04AtanH0) + (((-q11EdgeS005G002082P04AtanDown) * q11EdgeS005G002082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G002082P04AtanUp - q11EdgeS005G002082P04AtanDown)) = q11EdgeS005G002082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2804558b36463bda : q11EdgeS005G002082P04AtanShifted.lo = N3.frac (14098250987021247697216368045276557005408398236724972350204511740120758138637070203715435565187475590229606805675317670443405271801134693910700918982333956799820654759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9689f8d5b5d41a9a : q11EdgeS005G002082P04AtanShifted.hi = N3.frac (14098250987043452966295245611861993158483121722227953314114684380581571395084051747704038834263631444961678110656323145730772376479836279190179553073469453285399533401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P04AtanShifted_exact : atanS q11EdgeS005G002082P04AtanReduced = q11EdgeS005G002082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G002082P04AtanReduced q11EdgeS005G002082P04AtanRatio q11EdgeS005G002082P04AtanIndex q11EdgeS005G002082P04AtanSeries q11EdgeS005G002082P04AtanShifted
    q11EdgeS005G002082P04AtanIndex_exact q11EdgeS005G002082P04AtanRatio_exact q11EdgeS005G002082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082P04AtanSeries.lo = N3.frac (-16898570306924675022250829702821254822077220584573854355321971234628130064217701066621358061223585403416670967404707573451690660521264802584526936572329) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2037dcd61c41c9ca
  have hBridge9 : q11EdgeS005G002082P04AtanSeries.hi = N3.frac (-16898570306691835900210287845105479795290783274735837523141931453196714403411260392198064409772552702901162691926003824442118604185185963902523747630679) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5c2c6a259ad13b51
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-16898570306924675022250829702821254822077220584573854355321971234628130064217701066621358061223585403416670967404707573451690660521264802584526936572329 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (14098250987021247697216368045276557005408398236724972350204511740120758138637070203715435565187475590229606805675317670443405271801134693910700918982333956799820654759 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G002082P04AtanSeries.lo) = N3.frac (14098250987021247697216368045276557005408398236724972350204511740120758138637070203715435565187475590229606805675317670443405271801134693910700918982333956799820654759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-16898570306691835900210287845105479795290783274735837523141931453196714403411260392198064409772552702901162691926003824442118604185185963902523747630679 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (14098250987043452966295245611861993158483121722227953314114684380581571395084051747704038834263631444961678110656323145730772376479836279190179553073469453285399533401 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G002082P04AtanSeries.hi) = N3.frac (14098250987043452966295245611861993158483121722227953314114684380581571395084051747704038834263631444961678110656323145730772376479836279190179553073469453285399533401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G002082P04AtanShifted.lo = N3.frac (14098250987021247697216368045276557005408398236724972350204511740120758138637070203715435565187475590229606805675317670443405271801134693910700918982333956799820654759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2804558b36463bda
  have hBridge21 : q11EdgeS005G002082P04AtanShifted.hi = N3.frac (14098250987043452966295245611861993158483121722227953314114684380581571395084051747704038834263631444961678110656323145730772376479836279190179553073469453285399533401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9689f8d5b5d41a9a
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (14098250987021247697216368045276557005408398236724972350204511740120758138637070203715435565187475590229606805675317670443405271801134693910700918982333956799820654759 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (14098250987021247697216368045276557005408398236724972350204511740120758138637070203715435565187475590229606805675317670443405271801134693910700918982333956799820654759 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G002082P04AtanSeries.lo) = q11EdgeS005G002082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (14098250987043452966295245611861993158483121722227953314114684380581571395084051747704038834263631444961678110656323145730772376479836279190179553073469453285399533401 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (14098250987043452966295245611861993158483121722227953314114684380581571395084051747704038834263631444961678110656323145730772376479836279190179553073469453285399533401 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G002082P04AtanSeries.hi) = q11EdgeS005G002082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G002082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f7038e19dd307341 : q11EdgeS005G002082P04AtanPositive.lo = N3.frac (14098250987021247697216368045276557005408398236724972350204511740120758138637070203715435565187475590229606805675317670443405271801134693910700918982333956799820654759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ada470843cf05f3 : q11EdgeS005G002082P04AtanPositive.hi = N3.frac (14098250987043452966295245611861993158483121722227953314114684380581571395084051747704038834263631444961678110656323145730772376479836279190179553073469453285399533401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082P04AtanPositive_exact : atanP q11EdgeS005G002082P04AtanMagnitude = q11EdgeS005G002082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G002082P04AtanMagnitude q11EdgeS005G002082P04AtanReduced q11EdgeS005G002082P04AtanShifted q11EdgeS005G002082P04AtanPositive
    q11EdgeS005G002082P04AtanReduced_exact q11EdgeS005G002082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P04AtanMagnitude = N3.frac (354776030367800617979) (544481961637500000000) := by simp only [q11EdgeS005G002082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (354776030367800617979 : Int) * 1 ≤ (1 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G002082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P04AtanShifted.lo = N3.frac (14098250987021247697216368045276557005408398236724972350204511740120758138637070203715435565187475590229606805675317670443405271801134693910700918982333956799820654759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2804558b36463bda
  have hBridge10 : q11EdgeS005G002082P04AtanShifted.hi = N3.frac (14098250987043452966295245611861993158483121722227953314114684380581571395084051747704038834263631444961678110656323145730772376479836279190179553073469453285399533401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9689f8d5b5d41a9a
  have hBridge11 : q11EdgeS005G002082P04AtanPositive.lo = N3.frac (14098250987021247697216368045276557005408398236724972350204511740120758138637070203715435565187475590229606805675317670443405271801134693910700918982333956799820654759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f7038e19dd307341
  have hBridge12 : q11EdgeS005G002082P04AtanPositive.hi = N3.frac (14098250987043452966295245611861993158483121722227953314114684380581571395084051747704038834263631444961678110656323145730772376479836279190179553073469453285399533401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3ada470843cf05f3
  have hInt13 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (14098250987021247697216368045276557005408398236724972350204511740120758138637070203715435565187475590229606805675317670443405271801134693910700918982333956799820654759 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (14098250987021247697216368045276557005408398236724972350204511740120758138637070203715435565187475590229606805675317670443405271801134693910700918982333956799820654759 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G002082P04AtanShifted.lo = q11EdgeS005G002082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (14098250987043452966295245611861993158483121722227953314114684380581571395084051747704038834263631444961678110656323145730772376479836279190179553073469453285399533401 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (14098250987043452966295245611861993158483121722227953314114684380581571395084051747704038834263631444961678110656323145730772376479836279190179553073469453285399533401 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G002082P04AtanShifted.hi = q11EdgeS005G002082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G002082P04AtanValue_exact : atanI q11EdgeS005G002082P04AtanArgument = q11EdgeS005G002082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G002082P04AtanArgument q11EdgeS005G002082P04AtanMagnitude q11EdgeS005G002082P04AtanPositive q11EdgeS005G002082P04AtanValue
    q11EdgeS005G002082P04AtanMagnitude_exact q11EdgeS005G002082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P04AtanArgument = N3.frac (354776030367800617979) (544481961637500000000) := by simp only [q11EdgeS005G002082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 544481961637500000000 ≤ (354776030367800617979 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G002082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082P04AtanPositive.lo = N3.frac (14098250987021247697216368045276557005408398236724972350204511740120758138637070203715435565187475590229606805675317670443405271801134693910700918982333956799820654759) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f7038e19dd307341
  have hBridge10 : q11EdgeS005G002082P04AtanPositive.hi = N3.frac (14098250987043452966295245611861993158483121722227953314114684380581571395084051747704038834263631444961678110656323145730772376479836279190179553073469453285399533401) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3ada470843cf05f3
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (634955132325 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (14098250987021247697216368045276557005408398236724972350204511740120758138637070203715435565187475590229606805675317670443405271801134693910700918982333956799820654759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9963239374120876815656293989288712164939163085395433929403103410129013816936960014601836565470123566315510184568177663513827779361113171736459828609671898934210985984 rfl
  have hInt13 : (14098250987021247697216368045276557005408398236724972350204511740120758138637070203715435565187475590229606805675317670443405271801134693910700918982333956799820654759 : Int) * 1099511627776 < ((634955132325 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14449809835772156181320103096828158710485420827164223273800147500691276109301988311495244756143590989395323862717197567098230217943320996947887563390328101065789014015 rfl
  have hBridge14 : (rdn q11EdgeS005G002082P04AtanPositive.lo) = N3.frac (634955132325) 1099511627776 := root129_rdn_cert (634955132325 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((634955132327 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (14098250987043452966295245611861993158483121722227953314114684380581571395084051747704038834263631444961678110656323145730772376479836279190179553073469453285399533401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9965141714348597194042627745280568195993516902051206484448634836088727563436939663103802788988721902370543031664349067457135290847911861209588509642432064244391346175 rfl
  have hInt17 : (14098250987043452966295245611861993158483121722227953314114684380581571395084051747704038834263631444961678110656323145730772376479836279190179553073469453285399533401 : Int) * 1099511627776 ≤ (634955132327 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14447907495544435802933769340836302679431067010508450718754616074731562362802008662993278532624992653340291015621026163154922706456522307474758882357567935755608653824 rfl
  have hBridge18 : (rup q11EdgeS005G002082P04AtanPositive.hi) = N3.frac (634955132327) 1099511627776 := root129_rup_cert (634955132327 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G002082P04AtanValue.lo = N3.frac (634955132325) (1099511627776) := by simp only [q11EdgeS005G002082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G002082P04AtanValue.hi = N3.frac (634955132327) (1099511627776) := by simp only [q11EdgeS005G002082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (634955132325 : Int) * 1099511627776 = (634955132325 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G002082P04AtanPositive.lo) = q11EdgeS005G002082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (634955132327 : Int) * 1099511627776 = (634955132327 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G002082P04AtanPositive.hi) = q11EdgeS005G002082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G002082P04 : EV := ⟨⟨((127857416733 : Rat) / 1099511627776), ((63928708369 : Rat) / 549755813888)⟩, ⟨((605700448073 : Rat) / 2199023255552), ((151425112019 : Rat) / 549755813888)⟩, ⟨((634955132325 : Rat) / 1099511627776), ((634955132327 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G002082P04AtU_exact : edge q11EdgeS005G002082P04U q11EdgeS005G002082Y = q11EdgeS005G002082P04 := by
  refine q11Edge082_exact q11EdgeS005G002082P04U q11EdgeS005G002082Y q11EdgeS005G002082P04LogArgument q11EdgeS005G002082P04AtanArgument q11EdgeS005G002082P04LogValue q11EdgeS005G002082P04AtanValue q11EdgeS005G002082P04
    q11EdgeS005G002082P04LogArgument_exact q11EdgeS005G002082P04AtanArgument_exact q11EdgeS005G002082P04LogValue_exact q11EdgeS005G002082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082P04U = N3.frac (354776030367800617979) (493403098902687605000) := by simp only [q11EdgeS005G002082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 493403098902687605000 ≤ (354776030367800617979 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G002082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (98680619780537521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 98680619780537521 ≤ (108896392327500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G002082P04LogValue.lo = N3.frac (605700448073) (1099511627776) := by simp only [q11EdgeS005G002082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G002082P04LogValue.hi = N3.frac (151425112019) (274877906944) := by simp only [q11EdgeS005G002082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (605700448073 : Int) * (2199023255552 : Int) = (605700448073 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P04LogValue.lo) = N3.frac (605700448073) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (151425112019 : Int) * (549755813888 : Int) = (151425112019 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P04LogValue.hi) = N3.frac (151425112019) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G002082P04AtanValue.lo = N3.frac (634955132325) (1099511627776) := by simp only [q11EdgeS005G002082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G002082P04AtanValue.hi = N3.frac (634955132327) (1099511627776) := by simp only [q11EdgeS005G002082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((605700448073 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1593322807479 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1593322807479) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (354776030367800617979 : Int) * (-1593322807479 : Int) * (1085004888848433535989537832960000 : Int) = (-565272740731879041600811443064941 : Int) * 493403098902687605000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P04LogValue.lo) - (1 : Rat))) = N3.frac (-565272740731879041600811443064941) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108896392327500000 : Int) * (634955132325 : Int) * (3390640277651354799967305728 : Int) = (2160760100000714913638671875 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G002082Y * q11EdgeS005G002082P04AtanValue.lo) = N3.frac (2160760100000714913638671875) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1085004888848433535989537832960000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-565272740731879041600811443064941 : Int) * 3390640277651354799967305728 + (2160760100000714913638671875 : Int) * 1085004888848433535989537832960000) * (1085004888848433535989537832960000 : Int) = (126170491268349730763563556935059 : Int) * 1085004888848433535989537832960000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P04AtanValue.lo)) = N3.frac (126170491268349730763563556935059) (1085004888848433535989537832960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((151425112019 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-398330701869 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P04LogValue.hi) - (1 : Rat)) = N3.frac (-398330701869) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (271251222212108383997384458240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (354776030367800617979 : Int) * (-398330701869 : Int) * (271251222212108383997384458240000 : Int) = (-141318185182703678377427010302751 : Int) * 493403098902687605000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P04LogValue.hi) - (1 : Rat))) = N3.frac (-141318185182703678377427010302751) (271251222212108383997384458240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (108896392327500000 : Int) * (634955132327 : Int) * (3390640277651354799967305728 : Int) = (2160760100007520938159140625 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G002082Y * q11EdgeS005G002082P04AtanValue.hi) = N3.frac (2160760100007520938159140625) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (271251222212108383997384458240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (271251222212108383997384458240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-141318185182703678377427010302751 : Int) * 3390640277651354799967305728 + (2160760100007520938159140625 : Int) * 271251222212108383997384458240000) * (271251222212108383997384458240000 : Int) = (31542622817897996675304239697249 : Int) * 271251222212108383997384458240000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P04AtanValue.hi)) = N3.frac (31542622817897996675304239697249) (271251222212108383997384458240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1085004888848433535989537832960000 : Nat) := by decide +kernel
  have hInt79 : (127857416733 : Int) * 1085004888848433535989537832960000 ≤ (126170491268349730763563556935059 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (126170491268349730763563556935059 : Int) * 1099511627776 < ((127857416733 : Int)+1) * 1085004888848433535989537832960000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P04AtanValue.lo))) = N3.frac (127857416733) 1099511627776 := root129_rdn_cert (127857416733 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (271251222212108383997384458240000 : Nat) := by decide +kernel
  have hInt83 : ((127857416738 : Int)-1) * 271251222212108383997384458240000 < (31542622817897996675304239697249 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (31542622817897996675304239697249 : Int) * 1099511627776 ≤ (127857416738 : Int) * 271251222212108383997384458240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P04AtanValue.hi))) = N3.frac (127857416738) 1099511627776 := root129_rup_cert (127857416738 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G002082P04.g.lo = N3.frac (127857416733) (1099511627776) := by simp only [q11EdgeS005G002082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (127857416733 : Int) * 1099511627776 = (127857416733 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P04AtanValue.lo))) = q11EdgeS005G002082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G002082P04.g.hi = N3.frac (63928708369) (549755813888) := by simp only [q11EdgeS005G002082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (127857416738 : Int) * 549755813888 = (63928708369 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G002082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082P04AtanValue.hi))) = q11EdgeS005G002082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G002082P04.l.lo = N3.frac (605700448073) (2199023255552) := by simp only [q11EdgeS005G002082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (605700448073 : Int) * 2199023255552 = (605700448073 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P04LogValue.lo) = q11EdgeS005G002082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G002082P04.l.hi = N3.frac (151425112019) (549755813888) := by simp only [q11EdgeS005G002082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (151425112019 : Int) * 549755813888 = (151425112019 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082P04LogValue.hi) = q11EdgeS005G002082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G002082P04.a.lo = N3.frac (634955132325) (1099511627776) := by simp only [q11EdgeS005G002082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (634955132325 : Int) * 1099511627776 = (634955132325 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G002082P04AtanValue.lo = q11EdgeS005G002082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G002082P04.a.hi = N3.frac (634955132327) (1099511627776) := by simp only [q11EdgeS005G002082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (634955132327 : Int) * 1099511627776 = (634955132327 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G002082P04AtanValue.hi = q11EdgeS005G002082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G002082P04_exact : edge (q11EdgeS005G002082X - pinnedEdge 4) q11EdgeS005G002082Y = q11EdgeS005G002082P04 := by
  rw [q11EdgeS005G002082P04U_exact]
  exact q11EdgeS005G002082P04AtU_exact

end Li2Lean.P0.Q11Data
end
