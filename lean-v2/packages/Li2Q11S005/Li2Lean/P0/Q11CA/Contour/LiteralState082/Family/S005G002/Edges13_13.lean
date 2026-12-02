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

def q11EdgeS005G002082F04U : Rat := ((2945142299606910544229 : Rat) / 493403098902687605000)
def q11EdgeS005G002082F04LogArgument : Rat := ((8970323771482501254085623143638340965204441 : Rat) / 243446618006775326481245492220636025000000)
def q11EdgeS005G002082F04AtanArgument : Rat := ((2945142299606910544229 : Rat) / 544481961637500000000)
theorem q11EdgeS005G002082F04U_exact : q11EdgeS005G002082X + frequencyEdge 4 = q11EdgeS005G002082F04U := by
  have hBridge1 : q11EdgeS005G002082X = N3.frac (724828354544816321729) (493403098902687605000) := by simp only [q11EdgeS005G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((724828354544816321729 : Int) * 2 + (9 : Int) * 493403098902687605000) * (493403098902687605000 : Int) = (2945142299606910544229 : Int) * 493403098902687605000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082X + frequencyEdge 4) = N3.frac (2945142299606910544229) (493403098902687605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G002082F04U = N3.frac (2945142299606910544229) (493403098902687605000) := by simp only [q11EdgeS005G002082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2945142299606910544229 : Int) * 493403098902687605000 = (2945142299606910544229 : Int) * 493403098902687605000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G002082X + frequencyEdge 4) = q11EdgeS005G002082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G002082F04LogArgument_exact : q11EdgeS005G002082F04U ^ 2 + q11EdgeS005G002082Y ^ 2 = q11EdgeS005G002082F04LogArgument := by
  have hBridge1 : q11EdgeS005G002082F04U = N3.frac (2945142299606910544229) (493403098902687605000) := by simp only [q11EdgeS005G002082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2945142299606910544229 : Int) * (2945142299606910544229 : Int) * (243446618006775326481245492220636025000000 : Int) = (8673863164933881232404216893638340965204441 : Int) * 493403098902687605000 * 493403098902687605000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F04U * q11EdgeS005G002082F04U) = N3.frac (8673863164933881232404216893638340965204441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F04U ^ 2) = (q11EdgeS005G002082F04U * q11EdgeS005G002082F04U) := pow_two q11EdgeS005G002082F04U
  have hBridge8 : (q11EdgeS005G002082F04U ^ 2) = N3.frac (8673863164933881232404216893638340965204441) (243446618006775326481245492220636025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((8673863164933881232404216893638340965204441 : Int) * 9737864720271013059249819688825441 + (11858424261944800867256250000000000 : Int) * 243446618006775326481245492220636025000000) * (243446618006775326481245492220636025000000 : Int) = (8970323771482501254085623143638340965204441 : Int) * 243446618006775326481245492220636025000000 * 9737864720271013059249819688825441 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G002082F04U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = N3.frac (8970323771482501254085623143638340965204441) (243446618006775326481245492220636025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G002082F04LogArgument = N3.frac (8970323771482501254085623143638340965204441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8970323771482501254085623143638340965204441 : Int) * 243446618006775326481245492220636025000000 = (8970323771482501254085623143638340965204441 : Int) * 243446618006775326481245492220636025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G002082F04U ^ 2) + (q11EdgeS005G002082Y ^ 2)) = q11EdgeS005G002082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G002082F04AtanArgument_exact : q11EdgeS005G002082F04U / q11EdgeS005G002082Y = q11EdgeS005G002082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G002082F04U = N3.frac (2945142299606910544229) (493403098902687605000) := by simp only [q11EdgeS005G002082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082Y = N3.frac (108896392327500000) (98680619780537521) := by simp only [q11EdgeS005G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (108896392327500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2945142299606910544229 : Int) * 98680619780537521 * (544481961637500000000 : Int) = (2945142299606910544229 : Int) * 493403098902687605000 * (108896392327500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F04U / q11EdgeS005G002082Y) = N3.frac (2945142299606910544229) (544481961637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G002082F04AtanArgument = N3.frac (2945142299606910544229) (544481961637500000000) := by simp only [q11EdgeS005G002082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2945142299606910544229 : Int) * 544481961637500000000 = (2945142299606910544229 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082F04U / q11EdgeS005G002082Y) = q11EdgeS005G002082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G002082F04LogK : Int := 5
def q11EdgeS005G002082F04LogDown : Rat := ((633029902793 : Rat) / 549755813888)
def q11EdgeS005G002082F04LogUp : Rat := ((1266059805587 : Rat) / 1099511627776)
def q11EdgeS005G002082F04LogY : Rat := ((83274088905 : Rat) / 1182785716681)
theorem q11EdgeS005G002082F04LogK_exact : logRed q11EdgeS005G002082F04LogArgument = q11EdgeS005G002082F04LogK := by
  have hBridge1 : q11EdgeS005G002082F04LogArgument = N3.frac (8970323771482501254085623143638340965204441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (243446618006775326481245492220636025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (12976286296205282930813227646321910685161 : Int) * 8970323771482501254085623143638340965204441 + (-478139685740770153179181735457972823348110 : Int) * 243446618006775326481245492220636025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G002082F04LogArgument.num = (8970323771482501254085623143638340965204441 : Int) ∧ q11EdgeS005G002082F04LogArgument.den = (243446618006775326481245492220636025000000 : Nat) := N3.canonical hInt2 (12976286296205282930813227646321910685161) (-478139685740770153179181735457972823348110) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 8970323771482501254085623143638340965204441 := by decide +kernel
  have hInt6 : (8970323771482501254085623143638340965204441 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 8970323771482501254085623143638340965204441 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 243446618006775326481245492220636025000000 := by decide +kernel
  have hInt9 : (243446618006775326481245492220636025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 243446618006775326481245492220636025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7790291776216810447399855751060352800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8970323771482501254085623143638340965204441 : Int) * 1 * (7790291776216810447399855751060352800000000 : Int) = (8970323771482501254085623143638340965204441 : Int) * 243446618006775326481245492220636025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082F04LogArgument / pow2z (5 : Int)) = N3.frac (8970323771482501254085623143638340965204441) (7790291776216810447399855751060352800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7790291776216810447399855751060352800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (8970323771482501254085623143638340965204441 : Int) * 3 ≤ (4 : Int) * 7790291776216810447399855751060352800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G002082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (7790291776216810447399855751060352800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 7790291776216810447399855751060352800000000 ≤ (8970323771482501254085623143638340965204441 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G002082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 137 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G002082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G002082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8970323771482501254085623143638340965204441 : Int) - (Nat.log2 243446618006775326481245492220636025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G002082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G002082F04LogDown_exact : rdn (q11EdgeS005G002082F04LogArgument / pow2z q11EdgeS005G002082F04LogK) = q11EdgeS005G002082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G002082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G002082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F04LogArgument = N3.frac (8970323771482501254085623143638340965204441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7790291776216810447399855751060352800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8970323771482501254085623143638340965204441 : Int) * 1 * (7790291776216810447399855751060352800000000 : Int) = (8970323771482501254085623143638340965204441 : Int) * 243446618006775326481245492220636025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F04LogArgument / pow2z q11EdgeS005G002082F04LogK) = N3.frac (8970323771482501254085623143638340965204441) (7790291776216810447399855751060352800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7790291776216810447399855751060352800000000 : Nat) := by decide +kernel
  have hInt17 : (1266059805586 : Int) * 7790291776216810447399855751060352800000000 ≤ (8970323771482501254085623143638340965204441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8970323771482501254085623143638340965204441 : Int) * 1099511627776 < ((1266059805586 : Int)+1) * 7790291776216810447399855751060352800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G002082F04LogArgument / pow2z q11EdgeS005G002082F04LogK)) = N3.frac (1266059805586) 1099511627776 := root129_rdn_cert (1266059805586 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082F04LogDown = N3.frac (633029902793) (549755813888) := by simp only [q11EdgeS005G002082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1266059805586 : Int) * 549755813888 = (633029902793 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G002082F04LogArgument / pow2z q11EdgeS005G002082F04LogK)) = q11EdgeS005G002082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082F04LogUp_exact : rup (q11EdgeS005G002082F04LogArgument / pow2z q11EdgeS005G002082F04LogK) = q11EdgeS005G002082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G002082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G002082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G002082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F04LogArgument = N3.frac (8970323771482501254085623143638340965204441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (243446618006775326481245492220636025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7790291776216810447399855751060352800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8970323771482501254085623143638340965204441 : Int) * 1 * (7790291776216810447399855751060352800000000 : Int) = (8970323771482501254085623143638340965204441 : Int) * 243446618006775326481245492220636025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F04LogArgument / pow2z q11EdgeS005G002082F04LogK) = N3.frac (8970323771482501254085623143638340965204441) (7790291776216810447399855751060352800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7790291776216810447399855751060352800000000 : Nat) := by decide +kernel
  have hInt17 : ((1266059805587 : Int)-1) * 7790291776216810447399855751060352800000000 < (8970323771482501254085623143638340965204441 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (8970323771482501254085623143638340965204441 : Int) * 1099511627776 ≤ (1266059805587 : Int) * 7790291776216810447399855751060352800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G002082F04LogArgument / pow2z q11EdgeS005G002082F04LogK)) = N3.frac (1266059805587) 1099511627776 := root129_rup_cert (1266059805587 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G002082F04LogUp = N3.frac (1266059805587) (1099511627776) := by simp only [q11EdgeS005G002082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1266059805587 : Int) * 1099511627776 = (1266059805587 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G002082F04LogArgument / pow2z q11EdgeS005G002082F04LogK)) = q11EdgeS005G002082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G002082F04LogY_exact : logCoordinate q11EdgeS005G002082F04LogDown = q11EdgeS005G002082F04LogY := by
  have hBridge1 : q11EdgeS005G002082F04LogDown = N3.frac (633029902793) (549755813888) := by simp only [q11EdgeS005G002082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((633029902793 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (83274088905 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G002082F04LogDown - (1 : Rat)) = N3.frac (83274088905) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((633029902793 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1182785716681 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G002082F04LogDown + (1 : Rat)) = N3.frac (1182785716681) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (83274088905 : Int) * 549755813888 * (1182785716681 : Int) = (83274088905 : Int) * 549755813888 * (1182785716681 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G002082F04LogDown - (1 : Rat)) / (q11EdgeS005G002082F04LogDown + (1 : Rat))) = N3.frac (83274088905) (1182785716681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G002082F04LogDown = ((q11EdgeS005G002082F04LogDown - (1 : Rat)) / (q11EdgeS005G002082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G002082F04LogDown = N3.frac (83274088905) (1182785716681) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G002082F04LogY = N3.frac (83274088905) (1182785716681) := by simp only [q11EdgeS005G002082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (83274088905 : Int) * 1182785716681 = (83274088905 : Int) * 1182785716681 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G002082F04LogDown = q11EdgeS005G002082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G002082F04LogH0 : Rat := ((59043558655986083187053348889522267404583852241058485310254961339457627023451891973110614690081173186008129835272684663236 : Rat) / 58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811)
def q11EdgeS005G002082F04LogH1 : Rat := ((42260590526884572422065131804531082778501324068931813348120034089772235009168280184422770413019691 : Rat) / 126404492881315560152779326461965963666944392935475572949044040063054546510537823170200586882637153)
def q11EdgeS005G002082F04LogH2 : Rat := ((30225256944077101293727446607639975646237279824468250526549715099517626016 : Rat) / 150591034791023969233266508517877269531143864328564863470704067928831184455)
def q11EdgeS005G002082F04LogH3 : Rat := ((21611995596376213423644020235217535579409511195031 : Rat) / 150700610110498100489571747948453521992538125662317)
def q11EdgeS005G002082F04LogH4 : Rat := ((15451213732377075415104596 : Rat) / 138499223106874093363920339)
def q11EdgeS005G002082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082F04LogP1 : Rat := ((6934573882957844099025 : Rat) / 1398982051584586801655761)
def q11EdgeS005G002082F04LogP2 : Rat := ((48088314938201031269170638648137014005950625 : Rat) / 1957150780655819486877555168161734051851144489121)
def q11EdgeS005G002082F04LogP3 : Rat := ((333471972845900424200267637920975327918042038881859832391760640625 : Rat) / 2738018814382253986059391063961404900566252078701179335830983053251476081)
def q11EdgeS005G002082F04LogP4 : Rat := ((2312486033595608453812567456319598950755121296527084583063669980047336637902909937890625 : Rat) / 3830439178221683640993312923089877686877102816226532513607395153425895348804176459703048087352641)
def q11EdgeS005G002082F04LogP5 : Rat := ((16036105253276882035064315066595838730041550620074072556994760580678310519111591395877555732540814412119140625 : Rat) / 5358715660018549700883508124901225093928951590993577033814834433830982041921274586685220316040710717172670477901896214801)
def q11EdgeS005G002082F04LogP6 : Rat := ((111203556673736949862947071952771981230122409726937417713607603240732090379762505699846042756895188591145357105026149542910400390625 : Rat) / 7496747027911203807260331018877901113111978135182110127275512264472713001640542311553711228386748761381638289907904643279117802154950805315118561)
theorem q11EdgeS005G002082F04LogH6_exact : hsum (q11EdgeS005G002082F04LogY ^ 2) 6 0 = q11EdgeS005G002082F04LogH6 := by
  have hBridge1 : q11EdgeS005G002082F04LogY = N3.frac (83274088905) (1182785716681) := by simp only [q11EdgeS005G002082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (83274088905 : Int) * (83274088905 : Int) * (1398982051584586801655761 : Int) = (6934573882957844099025 : Int) * 1182785716681 * 1182785716681 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) = N3.frac (6934573882957844099025) (1398982051584586801655761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F04LogY ^ 2) = (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) := pow_two q11EdgeS005G002082F04LogY
  have hBridge8 : (q11EdgeS005G002082F04LogY ^ 2) = N3.frac (6934573882957844099025) (1398982051584586801655761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G002082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G002082F04LogH5_exact : hsum (q11EdgeS005G002082F04LogY ^ 2) 5 1 = q11EdgeS005G002082F04LogH5 := by
  have hBridge1 : q11EdgeS005G002082F04LogY = N3.frac (83274088905) (1182785716681) := by simp only [q11EdgeS005G002082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (83274088905 : Int) * (83274088905 : Int) * (1398982051584586801655761 : Int) = (6934573882957844099025 : Int) * 1182785716681 * 1182785716681 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) = N3.frac (6934573882957844099025) (1398982051584586801655761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F04LogY ^ 2) = (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) := pow_two q11EdgeS005G002082F04LogY
  have hBridge8 : (q11EdgeS005G002082F04LogY ^ 2) = N3.frac (6934573882957844099025) (1398982051584586801655761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6934573882957844099025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1398982051584586801655761 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH6)) = q11EdgeS005G002082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F04LogY ^ 2) 5 0 q11EdgeS005G002082F04LogH6 q11EdgeS005G002082F04LogH5 q11EdgeS005G002082F04LogH6_exact hBridge32
theorem q11EdgeS005G002082F04LogH4_exact : hsum (q11EdgeS005G002082F04LogY ^ 2) 4 2 = q11EdgeS005G002082F04LogH4 := by
  have hBridge1 : q11EdgeS005G002082F04LogY = N3.frac (83274088905) (1182785716681) := by simp only [q11EdgeS005G002082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (83274088905 : Int) * (83274088905 : Int) * (1398982051584586801655761 : Int) = (6934573882957844099025 : Int) * 1182785716681 * 1182785716681 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) = N3.frac (6934573882957844099025) (1398982051584586801655761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F04LogY ^ 2) = (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) := pow_two q11EdgeS005G002082F04LogY
  have hBridge8 : (q11EdgeS005G002082F04LogY ^ 2) = N3.frac (6934573882957844099025) (1398982051584586801655761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F04LogH4 = N3.frac (15451213732377075415104596) (138499223106874093363920339) := by simp only [q11EdgeS005G002082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15388802567430454818213371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6934573882957844099025 : Int) * (1 : Int) * (15388802567430454818213371 : Int) = (6934573882957844099025 : Int) * 1398982051584586801655761 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH5) = N3.frac (6934573882957844099025) (15388802567430454818213371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15388802567430454818213371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (138499223106874093363920339 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15388802567430454818213371 + (6934573882957844099025 : Int) * 9) * (138499223106874093363920339 : Int) = (15451213732377075415104596 : Int) * 9 * 15388802567430454818213371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH5)) = N3.frac (15451213732377075415104596) (138499223106874093363920339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138499223106874093363920339 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (138499223106874093363920339 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15451213732377075415104596 : Int) * 138499223106874093363920339 = (15451213732377075415104596 : Int) * 138499223106874093363920339 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH5)) = q11EdgeS005G002082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F04LogY ^ 2) 4 1 q11EdgeS005G002082F04LogH5 q11EdgeS005G002082F04LogH4 q11EdgeS005G002082F04LogH5_exact hBridge32
theorem q11EdgeS005G002082F04LogH3_exact : hsum (q11EdgeS005G002082F04LogY ^ 2) 3 3 = q11EdgeS005G002082F04LogH3 := by
  have hBridge1 : q11EdgeS005G002082F04LogY = N3.frac (83274088905) (1182785716681) := by simp only [q11EdgeS005G002082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (83274088905 : Int) * (83274088905 : Int) * (1398982051584586801655761 : Int) = (6934573882957844099025 : Int) * 1182785716681 * 1182785716681 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) = N3.frac (6934573882957844099025) (1398982051584586801655761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F04LogY ^ 2) = (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) := pow_two q11EdgeS005G002082F04LogY
  have hBridge8 : (q11EdgeS005G002082F04LogY ^ 2) = N3.frac (6934573882957844099025) (1398982051584586801655761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F04LogH3 = N3.frac (21611995596376213423644020235217535579409511195031) (150700610110498100489571747948453521992538125662317) := by simp only [q11EdgeS005G002082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F04LogH4 = N3.frac (15451213732377075415104596) (138499223106874093363920339) := by simp only [q11EdgeS005G002082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (138499223106874093363920339 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (21528658587214014355653106849779074570362589380331 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6934573882957844099025 : Int) * (15451213732377075415104596 : Int) * (21528658587214014355653106849779074570362589380331 : Int) = (11905287023171295427273340776923001292417402100 : Int) * 1398982051584586801655761 * 138499223106874093363920339 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH4) = N3.frac (11905287023171295427273340776923001292417402100) (21528658587214014355653106849779074570362589380331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21528658587214014355653106849779074570362589380331 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (150700610110498100489571747948453521992538125662317 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 21528658587214014355653106849779074570362589380331 + (11905287023171295427273340776923001292417402100 : Int) * 7) * (150700610110498100489571747948453521992538125662317 : Int) = (21611995596376213423644020235217535579409511195031 : Int) * 7 * 21528658587214014355653106849779074570362589380331 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH4)) = N3.frac (21611995596376213423644020235217535579409511195031) (150700610110498100489571747948453521992538125662317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (150700610110498100489571747948453521992538125662317 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (150700610110498100489571747948453521992538125662317 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21611995596376213423644020235217535579409511195031 : Int) * 150700610110498100489571747948453521992538125662317 = (21611995596376213423644020235217535579409511195031 : Int) * 150700610110498100489571747948453521992538125662317 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH4)) = q11EdgeS005G002082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F04LogY ^ 2) 3 2 q11EdgeS005G002082F04LogH4 q11EdgeS005G002082F04LogH3 q11EdgeS005G002082F04LogH4_exact hBridge32
theorem q11EdgeS005G002082F04LogH2_exact : hsum (q11EdgeS005G002082F04LogY ^ 2) 2 4 = q11EdgeS005G002082F04LogH2 := by
  have hBridge1 : q11EdgeS005G002082F04LogY = N3.frac (83274088905) (1182785716681) := by simp only [q11EdgeS005G002082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (83274088905 : Int) * (83274088905 : Int) * (1398982051584586801655761 : Int) = (6934573882957844099025 : Int) * 1182785716681 * 1182785716681 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) = N3.frac (6934573882957844099025) (1398982051584586801655761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F04LogY ^ 2) = (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) := pow_two q11EdgeS005G002082F04LogY
  have hBridge8 : (q11EdgeS005G002082F04LogY ^ 2) = N3.frac (6934573882957844099025) (1398982051584586801655761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F04LogH2 = N3.frac (30225256944077101293727446607639975646237279824468250526549715099517626016) (150591034791023969233266508517877269531143864328564863470704067928831184455) := by simp only [q11EdgeS005G002082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F04LogH3 = N3.frac (21611995596376213423644020235217535579409511195031) (150700610110498100489571747948453521992538125662317) := by simp only [q11EdgeS005G002082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (150700610110498100489571747948453521992538125662317 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30118206958204793846653301703575453906228772865712972694140813585766236891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6934573882957844099025 : Int) * (21611995596376213423644020235217535579409511195031 : Int) * (30118206958204793846653301703575453906228772865712972694140813585766236891 : Int) = (21409997174461489414828980812904348001701391751055566481780302750277825 : Int) * 1398982051584586801655761 * 150700610110498100489571747948453521992538125662317 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH3) = N3.frac (21409997174461489414828980812904348001701391751055566481780302750277825) (30118206958204793846653301703575453906228772865712972694140813585766236891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30118206958204793846653301703575453906228772865712972694140813585766236891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (150591034791023969233266508517877269531143864328564863470704067928831184455 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 30118206958204793846653301703575453906228772865712972694140813585766236891 + (21409997174461489414828980812904348001701391751055566481780302750277825 : Int) * 5) * (150591034791023969233266508517877269531143864328564863470704067928831184455 : Int) = (30225256944077101293727446607639975646237279824468250526549715099517626016 : Int) * 5 * 30118206958204793846653301703575453906228772865712972694140813585766236891 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH3)) = N3.frac (30225256944077101293727446607639975646237279824468250526549715099517626016) (150591034791023969233266508517877269531143864328564863470704067928831184455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (150591034791023969233266508517877269531143864328564863470704067928831184455 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (150591034791023969233266508517877269531143864328564863470704067928831184455 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30225256944077101293727446607639975646237279824468250526549715099517626016 : Int) * 150591034791023969233266508517877269531143864328564863470704067928831184455 = (30225256944077101293727446607639975646237279824468250526549715099517626016 : Int) * 150591034791023969233266508517877269531143864328564863470704067928831184455 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH3)) = q11EdgeS005G002082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F04LogY ^ 2) 2 3 q11EdgeS005G002082F04LogH3 q11EdgeS005G002082F04LogH2 q11EdgeS005G002082F04LogH3_exact hBridge32
theorem q11EdgeS005G002082F04LogH1_exact : hsum (q11EdgeS005G002082F04LogY ^ 2) 1 5 = q11EdgeS005G002082F04LogH1 := by
  have hBridge1 : q11EdgeS005G002082F04LogY = N3.frac (83274088905) (1182785716681) := by simp only [q11EdgeS005G002082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (83274088905 : Int) * (83274088905 : Int) * (1398982051584586801655761 : Int) = (6934573882957844099025 : Int) * 1182785716681 * 1182785716681 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) = N3.frac (6934573882957844099025) (1398982051584586801655761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F04LogY ^ 2) = (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) := pow_two q11EdgeS005G002082F04LogY
  have hBridge8 : (q11EdgeS005G002082F04LogY ^ 2) = N3.frac (6934573882957844099025) (1398982051584586801655761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F04LogH1 = N3.frac (42260590526884572422065131804531082778501324068931813348120034089772235009168280184422770413019691) (126404492881315560152779326461965963666944392935475572949044040063054546510537823170200586882637153) := by simp only [q11EdgeS005G002082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F04LogH2 = N3.frac (30225256944077101293727446607639975646237279824468250526549715099517626016) (150591034791023969233266508517877269531143864328564863470704067928831184455) := by simp only [q11EdgeS005G002082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (150591034791023969233266508517877269531143864328564863470704067928831184455 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (42134830960438520050926442153988654555648130978491857649681346687684848836845941056733528960879051 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6934573882957844099025 : Int) * (30225256944077101293727446607639975646237279824468250526549715099517626016 : Int) * (42134830960438520050926442153988654555648130978491857649681346687684848836845941056733528960879051 : Int) = (41919855482017457046229883514142740951064363479985232812895800695795390774113042563080484046880 : Int) * 1398982051584586801655761 * 150591034791023969233266508517877269531143864328564863470704067928831184455 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH2) = N3.frac (41919855482017457046229883514142740951064363479985232812895800695795390774113042563080484046880) (42134830960438520050926442153988654555648130978491857649681346687684848836845941056733528960879051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42134830960438520050926442153988654555648130978491857649681346687684848836845941056733528960879051 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (126404492881315560152779326461965963666944392935475572949044040063054546510537823170200586882637153 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 42134830960438520050926442153988654555648130978491857649681346687684848836845941056733528960879051 + (41919855482017457046229883514142740951064363479985232812895800695795390774113042563080484046880 : Int) * 3) * (126404492881315560152779326461965963666944392935475572949044040063054546510537823170200586882637153 : Int) = (42260590526884572422065131804531082778501324068931813348120034089772235009168280184422770413019691 : Int) * 3 * 42134830960438520050926442153988654555648130978491857649681346687684848836845941056733528960879051 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH2)) = N3.frac (42260590526884572422065131804531082778501324068931813348120034089772235009168280184422770413019691) (126404492881315560152779326461965963666944392935475572949044040063054546510537823170200586882637153) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126404492881315560152779326461965963666944392935475572949044040063054546510537823170200586882637153 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (126404492881315560152779326461965963666944392935475572949044040063054546510537823170200586882637153 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42260590526884572422065131804531082778501324068931813348120034089772235009168280184422770413019691 : Int) * 126404492881315560152779326461965963666944392935475572949044040063054546510537823170200586882637153 = (42260590526884572422065131804531082778501324068931813348120034089772235009168280184422770413019691 : Int) * 126404492881315560152779326461965963666944392935475572949044040063054546510537823170200586882637153 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH2)) = q11EdgeS005G002082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F04LogY ^ 2) 1 4 q11EdgeS005G002082F04LogH2 q11EdgeS005G002082F04LogH1 q11EdgeS005G002082F04LogH2_exact hBridge32
theorem q11EdgeS005G002082F04LogH0_exact : hsum (q11EdgeS005G002082F04LogY ^ 2) 0 6 = q11EdgeS005G002082F04LogH0 := by
  have hBridge1 : q11EdgeS005G002082F04LogY = N3.frac (83274088905) (1182785716681) := by simp only [q11EdgeS005G002082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (83274088905 : Int) * (83274088905 : Int) * (1398982051584586801655761 : Int) = (6934573882957844099025 : Int) * 1182785716681 * 1182785716681 := by decide +kernel
  have hBridge6 : (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) = N3.frac (6934573882957844099025) (1398982051584586801655761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F04LogY ^ 2) = (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) := pow_two q11EdgeS005G002082F04LogY
  have hBridge8 : (q11EdgeS005G002082F04LogY ^ 2) = N3.frac (6934573882957844099025) (1398982051584586801655761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G002082F04LogH0 = N3.frac (59043558655986083187053348889522267404583852241058485310254961339457627023451891973110614690081173186008129835272684663236) (58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811) := by simp only [q11EdgeS005G002082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G002082F04LogH1 = N3.frac (42260590526884572422065131804531082778501324068931813348120034089772235009168280184422770413019691) (126404492881315560152779326461965963666944392935475572949044040063054546510537823170200586882637153) := by simp only [q11EdgeS005G002082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (126404492881315560152779326461965963666944392935475572949044040063054546510537823170200586882637153 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6934573882957844099025 : Int) * (42260590526884572422065131804531082778501324068931813348120034089772235009168280184422770413019691 : Int) * (58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811 : Int) = (97686395782036477334759515608791371365384740129137938291782567316824562317871519573191213633355297108754578351826300425 : Int) * 1398982051584586801655761 * 126404492881315560152779326461965963666944392935475572949044040063054546510537823170200586882637153 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH1) = N3.frac (97686395782036477334759515608791371365384740129137938291782567316824562317871519573191213633355297108754578351826300425) (58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811 + (97686395782036477334759515608791371365384740129137938291782567316824562317871519573191213633355297108754578351826300425 : Int) * 1) * (58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811 : Int) = (59043558655986083187053348889522267404583852241058485310254961339457627023451891973110614690081173186008129835272684663236 : Int) * 1 * 58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH1)) = N3.frac (59043558655986083187053348889522267404583852241058485310254961339457627023451891973110614690081173186008129835272684663236) (58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59043558655986083187053348889522267404583852241058485310254961339457627023451891973110614690081173186008129835272684663236 : Int) * 58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811 = (59043558655986083187053348889522267404583852241058485310254961339457627023451891973110614690081173186008129835272684663236 : Int) * 58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G002082F04LogY ^ 2) * q11EdgeS005G002082F04LogH1)) = q11EdgeS005G002082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G002082F04LogY ^ 2) 0 5 q11EdgeS005G002082F04LogH1 q11EdgeS005G002082F04LogH0 q11EdgeS005G002082F04LogH1_exact hBridge32
theorem q11EdgeS005G002082F04LogP0_exact : (q11EdgeS005G002082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G002082F04LogP0 := by
  have hBridge1 : q11EdgeS005G002082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G002082F04LogP1_exact : (q11EdgeS005G002082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G002082F04LogP1 := by
  have hBridge1 : q11EdgeS005G002082F04LogP1 = N3.frac (6934573882957844099025) (1398982051584586801655761) := by simp only [q11EdgeS005G002082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F04LogY = N3.frac (83274088905) (1182785716681) := by simp only [q11EdgeS005G002082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (83274088905 : Int) * (83274088905 : Int) * (1398982051584586801655761 : Int) = (6934573882957844099025 : Int) * 1182785716681 * 1182785716681 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) = N3.frac (6934573882957844099025) (1398982051584586801655761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F04LogY ^ 2) = (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) := pow_two q11EdgeS005G002082F04LogY
  have hBridge10 : (q11EdgeS005G002082F04LogY ^ 2) = N3.frac (6934573882957844099025) (1398982051584586801655761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (6934573882957844099025 : Int) * (1398982051584586801655761 : Int) = (6934573882957844099025 : Int) * 1 * 1398982051584586801655761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F04LogP0 * (q11EdgeS005G002082F04LogY ^ 2)) = N3.frac (6934573882957844099025) (1398982051584586801655761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6934573882957844099025 : Int) * 1398982051584586801655761 = (6934573882957844099025 : Int) * 1398982051584586801655761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F04LogP0 * (q11EdgeS005G002082F04LogY ^ 2)) = q11EdgeS005G002082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F04LogY ^ 2) 0 q11EdgeS005G002082F04LogP0 q11EdgeS005G002082F04LogP1 q11EdgeS005G002082F04LogP0_exact hBridge19
theorem q11EdgeS005G002082F04LogP2_exact : (q11EdgeS005G002082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G002082F04LogP2 := by
  have hBridge1 : q11EdgeS005G002082F04LogP2 = N3.frac (48088314938201031269170638648137014005950625) (1957150780655819486877555168161734051851144489121) := by simp only [q11EdgeS005G002082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F04LogP1 = N3.frac (6934573882957844099025) (1398982051584586801655761) := by simp only [q11EdgeS005G002082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F04LogY = N3.frac (83274088905) (1182785716681) := by simp only [q11EdgeS005G002082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (83274088905 : Int) * (83274088905 : Int) * (1398982051584586801655761 : Int) = (6934573882957844099025 : Int) * 1182785716681 * 1182785716681 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) = N3.frac (6934573882957844099025) (1398982051584586801655761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F04LogY ^ 2) = (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) := pow_two q11EdgeS005G002082F04LogY
  have hBridge10 : (q11EdgeS005G002082F04LogY ^ 2) = N3.frac (6934573882957844099025) (1398982051584586801655761) := hBridge9.trans hBridge8
  have hInt11 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1957150780655819486877555168161734051851144489121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6934573882957844099025 : Int) * (6934573882957844099025 : Int) * (1957150780655819486877555168161734051851144489121 : Int) = (48088314938201031269170638648137014005950625 : Int) * 1398982051584586801655761 * 1398982051584586801655761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F04LogP1 * (q11EdgeS005G002082F04LogY ^ 2)) = N3.frac (48088314938201031269170638648137014005950625) (1957150780655819486877555168161734051851144489121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1957150780655819486877555168161734051851144489121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1957150780655819486877555168161734051851144489121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (48088314938201031269170638648137014005950625 : Int) * 1957150780655819486877555168161734051851144489121 = (48088314938201031269170638648137014005950625 : Int) * 1957150780655819486877555168161734051851144489121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F04LogP1 * (q11EdgeS005G002082F04LogY ^ 2)) = q11EdgeS005G002082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F04LogY ^ 2) 1 q11EdgeS005G002082F04LogP1 q11EdgeS005G002082F04LogP2 q11EdgeS005G002082F04LogP1_exact hBridge19
theorem q11EdgeS005G002082F04LogP3_exact : (q11EdgeS005G002082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G002082F04LogP3 := by
  have hBridge1 : q11EdgeS005G002082F04LogP3 = N3.frac (333471972845900424200267637920975327918042038881859832391760640625) (2738018814382253986059391063961404900566252078701179335830983053251476081) := by simp only [q11EdgeS005G002082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F04LogP2 = N3.frac (48088314938201031269170638648137014005950625) (1957150780655819486877555168161734051851144489121) := by simp only [q11EdgeS005G002082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F04LogY = N3.frac (83274088905) (1182785716681) := by simp only [q11EdgeS005G002082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (83274088905 : Int) * (83274088905 : Int) * (1398982051584586801655761 : Int) = (6934573882957844099025 : Int) * 1182785716681 * 1182785716681 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) = N3.frac (6934573882957844099025) (1398982051584586801655761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F04LogY ^ 2) = (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) := pow_two q11EdgeS005G002082F04LogY
  have hBridge10 : (q11EdgeS005G002082F04LogY ^ 2) = N3.frac (6934573882957844099025) (1398982051584586801655761) := hBridge9.trans hBridge8
  have hInt11 : (1957150780655819486877555168161734051851144489121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2738018814382253986059391063961404900566252078701179335830983053251476081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (48088314938201031269170638648137014005950625 : Int) * (6934573882957844099025 : Int) * (2738018814382253986059391063961404900566252078701179335830983053251476081 : Int) = (333471972845900424200267637920975327918042038881859832391760640625 : Int) * 1957150780655819486877555168161734051851144489121 * 1398982051584586801655761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F04LogP2 * (q11EdgeS005G002082F04LogY ^ 2)) = N3.frac (333471972845900424200267637920975327918042038881859832391760640625) (2738018814382253986059391063961404900566252078701179335830983053251476081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2738018814382253986059391063961404900566252078701179335830983053251476081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2738018814382253986059391063961404900566252078701179335830983053251476081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (333471972845900424200267637920975327918042038881859832391760640625 : Int) * 2738018814382253986059391063961404900566252078701179335830983053251476081 = (333471972845900424200267637920975327918042038881859832391760640625 : Int) * 2738018814382253986059391063961404900566252078701179335830983053251476081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F04LogP2 * (q11EdgeS005G002082F04LogY ^ 2)) = q11EdgeS005G002082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F04LogY ^ 2) 2 q11EdgeS005G002082F04LogP2 q11EdgeS005G002082F04LogP3 q11EdgeS005G002082F04LogP2_exact hBridge19
theorem q11EdgeS005G002082F04LogP4_exact : (q11EdgeS005G002082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G002082F04LogP4 := by
  have hBridge1 : q11EdgeS005G002082F04LogP4 = N3.frac (2312486033595608453812567456319598950755121296527084583063669980047336637902909937890625) (3830439178221683640993312923089877686877102816226532513607395153425895348804176459703048087352641) := by simp only [q11EdgeS005G002082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F04LogP3 = N3.frac (333471972845900424200267637920975327918042038881859832391760640625) (2738018814382253986059391063961404900566252078701179335830983053251476081) := by simp only [q11EdgeS005G002082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F04LogY = N3.frac (83274088905) (1182785716681) := by simp only [q11EdgeS005G002082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (83274088905 : Int) * (83274088905 : Int) * (1398982051584586801655761 : Int) = (6934573882957844099025 : Int) * 1182785716681 * 1182785716681 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) = N3.frac (6934573882957844099025) (1398982051584586801655761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F04LogY ^ 2) = (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) := pow_two q11EdgeS005G002082F04LogY
  have hBridge10 : (q11EdgeS005G002082F04LogY ^ 2) = N3.frac (6934573882957844099025) (1398982051584586801655761) := hBridge9.trans hBridge8
  have hInt11 : (2738018814382253986059391063961404900566252078701179335830983053251476081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3830439178221683640993312923089877686877102816226532513607395153425895348804176459703048087352641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (333471972845900424200267637920975327918042038881859832391760640625 : Int) * (6934573882957844099025 : Int) * (3830439178221683640993312923089877686877102816226532513607395153425895348804176459703048087352641 : Int) = (2312486033595608453812567456319598950755121296527084583063669980047336637902909937890625 : Int) * 2738018814382253986059391063961404900566252078701179335830983053251476081 * 1398982051584586801655761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F04LogP3 * (q11EdgeS005G002082F04LogY ^ 2)) = N3.frac (2312486033595608453812567456319598950755121296527084583063669980047336637902909937890625) (3830439178221683640993312923089877686877102816226532513607395153425895348804176459703048087352641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3830439178221683640993312923089877686877102816226532513607395153425895348804176459703048087352641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3830439178221683640993312923089877686877102816226532513607395153425895348804176459703048087352641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2312486033595608453812567456319598950755121296527084583063669980047336637902909937890625 : Int) * 3830439178221683640993312923089877686877102816226532513607395153425895348804176459703048087352641 = (2312486033595608453812567456319598950755121296527084583063669980047336637902909937890625 : Int) * 3830439178221683640993312923089877686877102816226532513607395153425895348804176459703048087352641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F04LogP3 * (q11EdgeS005G002082F04LogY ^ 2)) = q11EdgeS005G002082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F04LogY ^ 2) 3 q11EdgeS005G002082F04LogP3 q11EdgeS005G002082F04LogP4 q11EdgeS005G002082F04LogP3_exact hBridge19
theorem q11EdgeS005G002082F04LogP5_exact : (q11EdgeS005G002082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G002082F04LogP5 := by
  have hBridge1 : q11EdgeS005G002082F04LogP5 = N3.frac (16036105253276882035064315066595838730041550620074072556994760580678310519111591395877555732540814412119140625) (5358715660018549700883508124901225093928951590993577033814834433830982041921274586685220316040710717172670477901896214801) := by simp only [q11EdgeS005G002082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F04LogP4 = N3.frac (2312486033595608453812567456319598950755121296527084583063669980047336637902909937890625) (3830439178221683640993312923089877686877102816226532513607395153425895348804176459703048087352641) := by simp only [q11EdgeS005G002082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F04LogY = N3.frac (83274088905) (1182785716681) := by simp only [q11EdgeS005G002082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (83274088905 : Int) * (83274088905 : Int) * (1398982051584586801655761 : Int) = (6934573882957844099025 : Int) * 1182785716681 * 1182785716681 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) = N3.frac (6934573882957844099025) (1398982051584586801655761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F04LogY ^ 2) = (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) := pow_two q11EdgeS005G002082F04LogY
  have hBridge10 : (q11EdgeS005G002082F04LogY ^ 2) = N3.frac (6934573882957844099025) (1398982051584586801655761) := hBridge9.trans hBridge8
  have hInt11 : (3830439178221683640993312923089877686877102816226532513607395153425895348804176459703048087352641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5358715660018549700883508124901225093928951590993577033814834433830982041921274586685220316040710717172670477901896214801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2312486033595608453812567456319598950755121296527084583063669980047336637902909937890625 : Int) * (6934573882957844099025 : Int) * (5358715660018549700883508124901225093928951590993577033814834433830982041921274586685220316040710717172670477901896214801 : Int) = (16036105253276882035064315066595838730041550620074072556994760580678310519111591395877555732540814412119140625 : Int) * 3830439178221683640993312923089877686877102816226532513607395153425895348804176459703048087352641 * 1398982051584586801655761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F04LogP4 * (q11EdgeS005G002082F04LogY ^ 2)) = N3.frac (16036105253276882035064315066595838730041550620074072556994760580678310519111591395877555732540814412119140625) (5358715660018549700883508124901225093928951590993577033814834433830982041921274586685220316040710717172670477901896214801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5358715660018549700883508124901225093928951590993577033814834433830982041921274586685220316040710717172670477901896214801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5358715660018549700883508124901225093928951590993577033814834433830982041921274586685220316040710717172670477901896214801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16036105253276882035064315066595838730041550620074072556994760580678310519111591395877555732540814412119140625 : Int) * 5358715660018549700883508124901225093928951590993577033814834433830982041921274586685220316040710717172670477901896214801 = (16036105253276882035064315066595838730041550620074072556994760580678310519111591395877555732540814412119140625 : Int) * 5358715660018549700883508124901225093928951590993577033814834433830982041921274586685220316040710717172670477901896214801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F04LogP4 * (q11EdgeS005G002082F04LogY ^ 2)) = q11EdgeS005G002082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F04LogY ^ 2) 4 q11EdgeS005G002082F04LogP4 q11EdgeS005G002082F04LogP5 q11EdgeS005G002082F04LogP4_exact hBridge19
theorem q11EdgeS005G002082F04LogP6_exact : (q11EdgeS005G002082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G002082F04LogP6 := by
  have hBridge1 : q11EdgeS005G002082F04LogP6 = N3.frac (111203556673736949862947071952771981230122409726937417713607603240732090379762505699846042756895188591145357105026149542910400390625) (7496747027911203807260331018877901113111978135182110127275512264472713001640542311553711228386748761381638289907904643279117802154950805315118561) := by simp only [q11EdgeS005G002082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G002082F04LogP5 = N3.frac (16036105253276882035064315066595838730041550620074072556994760580678310519111591395877555732540814412119140625) (5358715660018549700883508124901225093928951590993577033814834433830982041921274586685220316040710717172670477901896214801) := by simp only [q11EdgeS005G002082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F04LogY = N3.frac (83274088905) (1182785716681) := by simp only [q11EdgeS005G002082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (83274088905 : Int) * (83274088905 : Int) * (1398982051584586801655761 : Int) = (6934573882957844099025 : Int) * 1182785716681 * 1182785716681 := by decide +kernel
  have hBridge8 : (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) = N3.frac (6934573882957844099025) (1398982051584586801655761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F04LogY ^ 2) = (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) := pow_two q11EdgeS005G002082F04LogY
  have hBridge10 : (q11EdgeS005G002082F04LogY ^ 2) = N3.frac (6934573882957844099025) (1398982051584586801655761) := hBridge9.trans hBridge8
  have hInt11 : (5358715660018549700883508124901225093928951590993577033814834433830982041921274586685220316040710717172670477901896214801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7496747027911203807260331018877901113111978135182110127275512264472713001640542311553711228386748761381638289907904643279117802154950805315118561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16036105253276882035064315066595838730041550620074072556994760580678310519111591395877555732540814412119140625 : Int) * (6934573882957844099025 : Int) * (7496747027911203807260331018877901113111978135182110127275512264472713001640542311553711228386748761381638289907904643279117802154950805315118561 : Int) = (111203556673736949862947071952771981230122409726937417713607603240732090379762505699846042756895188591145357105026149542910400390625 : Int) * 5358715660018549700883508124901225093928951590993577033814834433830982041921274586685220316040710717172670477901896214801 * 1398982051584586801655761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G002082F04LogP5 * (q11EdgeS005G002082F04LogY ^ 2)) = N3.frac (111203556673736949862947071952771981230122409726937417713607603240732090379762505699846042756895188591145357105026149542910400390625) (7496747027911203807260331018877901113111978135182110127275512264472713001640542311553711228386748761381638289907904643279117802154950805315118561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7496747027911203807260331018877901113111978135182110127275512264472713001640542311553711228386748761381638289907904643279117802154950805315118561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7496747027911203807260331018877901113111978135182110127275512264472713001640542311553711228386748761381638289907904643279117802154950805315118561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (111203556673736949862947071952771981230122409726937417713607603240732090379762505699846042756895188591145357105026149542910400390625 : Int) * 7496747027911203807260331018877901113111978135182110127275512264472713001640542311553711228386748761381638289907904643279117802154950805315118561 = (111203556673736949862947071952771981230122409726937417713607603240732090379762505699846042756895188591145357105026149542910400390625 : Int) * 7496747027911203807260331018877901113111978135182110127275512264472713001640542311553711228386748761381638289907904643279117802154950805315118561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G002082F04LogP5 * (q11EdgeS005G002082F04LogY ^ 2)) = q11EdgeS005G002082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F04LogY ^ 2) 5 q11EdgeS005G002082F04LogP5 q11EdgeS005G002082F04LogP6 q11EdgeS005G002082F04LogP5_exact hBridge19
def q11EdgeS005G002082F04LogPositive : QI := ⟨((495711980469 : Rat) / 137438953472), ((1982847921877 : Rat) / 549755813888)⟩
theorem q11EdgeS005G002082F04LogPositive_exact : logPos q11EdgeS005G002082F04LogArgument q11EdgeS005G002082F04LogK = q11EdgeS005G002082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G002082F04LogArgument q11EdgeS005G002082F04LogK q11EdgeS005G002082F04LogDown q11EdgeS005G002082F04LogUp q11EdgeS005G002082F04LogY q11EdgeS005G002082F04LogH0 q11EdgeS005G002082F04LogP6 q11EdgeS005G002082F04LogPositive
    q11EdgeS005G002082F04LogDown_exact q11EdgeS005G002082F04LogUp_exact q11EdgeS005G002082F04LogY_exact q11EdgeS005G002082F04LogH0_exact q11EdgeS005G002082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F04LogDown = N3.frac (633029902793) (549755813888) := by simp only [q11EdgeS005G002082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082F04LogUp = N3.frac (1266059805587) (1099511627776) := by simp only [q11EdgeS005G002082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082F04LogY = N3.frac (83274088905) (1182785716681) := by simp only [q11EdgeS005G002082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G002082F04LogH0 = N3.frac (59043558655986083187053348889522267404583852241058485310254961339457627023451891973110614690081173186008129835272684663236) (58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811) := by simp only [q11EdgeS005G002082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082F04LogP6 = N3.frac (111203556673736949862947071952771981230122409726937417713607603240732090379762505699846042756895188591145357105026149542910400390625) (7496747027911203807260331018877901113111978135182110127275512264472713001640542311553711228386748761381638289907904643279117802154950805315118561) := by simp only [q11EdgeS005G002082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (633029902793 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G002082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1182785716681 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1182785716681 ≤ (83274088905 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G002082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (69720335766672120702850901700452601835634222046131225164893072289949484635634851030128174088244526805820419997550295963955100952750291 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (83274088905 : Int) * (59043558655986083187053348889522267404583852241058485310254961339457627023451891973110614690081173186008129835272684663236 : Int) * (69720335766672120702850901700452601835634222046131225164893072289949484635634851030128174088244526805820419997550295963955100952750291 : Int) = (4916798552786167401761406320404060318826499316049287797030808158799332317231263372159269197101018637558343105955280547564344648996580 : Int) * 1182785716681 * 58945872260204046709718589373913476033218467500929347371963178772140802461134020453537423476447817888899375256920858362811 := by decide +kernel
  have hBridge21 : (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogH0) = N3.frac (4916798552786167401761406320404060318826499316049287797030808158799332317231263372159269197101018637558343105955280547564344648996580) (69720335766672120702850901700452601835634222046131225164893072289949484635634851030128174088244526805820419997550295963955100952750291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (69720335766672120702850901700452601835634222046131225164893072289949484635634851030128174088244526805820419997550295963955100952750291 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (69720335766672120702850901700452601835634222046131225164893072289949484635634851030128174088244526805820419997550295963955100952750291 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (4916798552786167401761406320404060318826499316049287797030808158799332317231263372159269197101018637558343105955280547564344648996580 : Int) * (69720335766672120702850901700452601835634222046131225164893072289949484635634851030128174088244526805820419997550295963955100952750291 : Int) = (9833597105572334803522812640808120637652998632098575594061616317598664634462526744318538394202037275116686211910561095128689297993160 : Int) * 1 * 69720335766672120702850901700452601835634222046131225164893072289949484635634851030128174088244526805820419997550295963955100952750291 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogH0)) = N3.frac (9833597105572334803522812640808120637652998632098575594061616317598664634462526744318538394202037275116686211910561095128689297993160) (69720335766672120702850901700452601835634222046131225164893072289949484635634851030128174088244526805820419997550295963955100952750291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (7496747027911203807260331018877901113111978135182110127275512264472713001640542311553711228386748761381638289907904643279117802154950805315118561 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (8867045306184109905599866415304793208505198704826974027339434899675763062213835566716560721892737505174270100482632242987898999543269054476940611216870416041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (83274088905 : Int) * (111203556673736949862947071952771981230122409726937417713607603240732090379762505699846042756895188591145357105026149542910400390625 : Int) * (8867045306184109905599866415304793208505198704826974027339434899675763062213835566716560721892737505174270100482632242987898999543269054476940611216870416041 : Int) = (9260374865000976841470582035104565926150204811633823296054081380552690211570838112434548609350121236505780163341920999386145794578052978515625 : Int) * 1182785716681 * 7496747027911203807260331018877901113111978135182110127275512264472713001640542311553711228386748761381638289907904643279117802154950805315118561 := by decide +kernel
  have hBridge31 : (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogP6) = N3.frac (9260374865000976841470582035104565926150204811633823296054081380552690211570838112434548609350121236505780163341920999386145794578052978515625) (8867045306184109905599866415304793208505198704826974027339434899675763062213835566716560721892737505174270100482632242987898999543269054476940611216870416041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1182785716681 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (83274088905 : Int) * (83274088905 : Int) * (1398982051584586801655761 : Int) = (6934573882957844099025 : Int) * 1182785716681 * 1182785716681 := by decide +kernel
  have hBridge36 : (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) = N3.frac (6934573882957844099025) (1398982051584586801655761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G002082F04LogY ^ 2) = (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogY) := pow_two q11EdgeS005G002082F04LogY
  have hBridge38 : (q11EdgeS005G002082F04LogY ^ 2) = N3.frac (6934573882957844099025) (1398982051584586801655761) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1398982051584586801655761 - (6934573882957844099025 : Int) * 1) * (1398982051584586801655761 : Int) = (1392047477701628957556736 : Int) * 1 * 1398982051584586801655761 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G002082F04LogY ^ 2)) = N3.frac (1392047477701628957556736) (1398982051584586801655761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8867045306184109905599866415304793208505198704826974027339434899675763062213835566716560721892737505174270100482632242987898999543269054476940611216870416041 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1398982051584586801655761 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (8823092504409690255919894607491219001963697505195477635000492899877616876837320604706008869580143607641823364144496669561397752958511586151109730891533910016 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1392047477701628957556736 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (9260374865000976841470582035104565926150204811633823296054081380552690211570838112434548609350121236505780163341920999386145794578052978515625 : Int) * 1398982051584586801655761 * (8823092504409690255919894607491219001963697505195477635000492899877616876837320604706008869580143607641823364144496669561397752958511586151109730891533910016 : Int) = (9260374865000976841470582035104565926150204811633823296054081380552690211570838112434548609350121236505780163341920999386145794578052978515625 : Int) * 8867045306184109905599866415304793208505198704826974027339434899675763062213835566716560721892737505174270100482632242987898999543269054476940611216870416041 * (1392047477701628957556736 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogP6) / ((1 : Rat) - (q11EdgeS005G002082F04LogY ^ 2))) = N3.frac (9260374865000976841470582035104565926150204811633823296054081380552690211570838112434548609350121236505780163341920999386145794578052978515625) (8823092504409690255919894607491219001963697505195477635000492899877616876837320604706008869580143607641823364144496669561397752958511586151109730891533910016) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (8823092504409690255919894607491219001963697505195477635000492899877616876837320604706008869580143607641823364144496669561397752958511586151109730891533910016 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (4411546252204845127959947303745609500981848752597738817500246449938808438418660302353004434790071803820911682072248334780698876479255793075554865445766955008 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (9260374865000976841470582035104565926150204811633823296054081380552690211570838112434548609350121236505780163341920999386145794578052978515625 : Int) * (4411546252204845127959947303745609500981848752597738817500246449938808438418660302353004434790071803820911682072248334780698876479255793075554865445766955008 : Int) = (9260374865000976841470582035104565926150204811633823296054081380552690211570838112434548609350121236505780163341920999386145794578052978515625 : Int) * 1 * 8823092504409690255919894607491219001963697505195477635000492899877616876837320604706008869580143607641823364144496669561397752958511586151109730891533910016 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogP6) / ((1 : Rat) - (q11EdgeS005G002082F04LogY ^ 2)))) = N3.frac (9260374865000976841470582035104565926150204811633823296054081380552690211570838112434548609350121236505780163341920999386145794578052978515625) (4411546252204845127959947303745609500981848752597738817500246449938808438418660302353004434790071803820911682072248334780698876479255793075554865445766955008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS005G002082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G002082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G002082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G002082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1266059805587 : Int) * 549755813888 - (633029902793 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G002082F04LogUp - q11EdgeS005G002082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1266059805586 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (633029902793 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1266059805586 : Int) = (1 : Int) * 1099511627776 * (633029902793 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G002082F04LogUp - q11EdgeS005G002082F04LogDown) / q11EdgeS005G002082F04LogDown) = N3.frac (1) (1266059805586) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (69720335766672120702850901700452601835634222046131225164893072289949484635634851030128174088244526805820419997550295963955100952750291 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (4411546252204845127959947303745609500981848752597738817500246449938808438418660302353004434790071803820911682072248334780698876479255793075554865445766955008 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((9833597105572334803522812640808120637652998632098575594061616317598664634462526744318538394202037275116686211910561095128689297993160 : Int) * 4411546252204845127959947303745609500981848752597738817500246449938808438418660302353004434790071803820911682072248334780698876479255793075554865445766955008 - (9260374865000976841470582035104565926150204811633823296054081380552690211570838112434548609350121236505780163341920999386145794578052978515625 : Int) * 69720335766672120702850901700452601835634222046131225164893072289949484635634851030128174088244526805820419997550295963955100952750291) * (48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088 : Int) = (6844417023772902031105922850754284785001204792683248137993761697514939222884367640277164973335527457915044135636644409761553389330225620417704145888056291005 : Int) * 69720335766672120702850901700452601835634222046131225164893072289949484635634851030128174088244526805820419997550295963955100952750291 * 4411546252204845127959947303745609500981848752597738817500246449938808438418660302353004434790071803820911682072248334780698876479255793075554865445766955008 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogP6) / ((1 : Rat) - (q11EdgeS005G002082F04LogY ^ 2))))) = N3.frac (6844417023772902031105922850754284785001204792683248137993761697514939222884367640277164973335527457915044135636644409761553389330225620417704145888056291005) (48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G002082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4627896192002610817676488908882303668098481777055275630235930533344926149616743404949478986996726021006586885718796890505570186736279842742071487417548800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((6844417023772902031105922850754284785001204792683248137993761697514939222884367640277164973335527457915044135636644409761553389330225620417704145888056291005 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088) * (4627896192002610817676488908882303668098481777055275630235930533344926149616743404949478986996726021006586885718796890505570186736279842742071487417548800000000000000000000 : Int) = (16691800459688177280428821288181557851134360188956543081478255924263499080877357895365519491794588822335180316491481842039750456990485290417128403319428630405755245038563373 : Int) * 48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088 * 200000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogP6) / ((1 : Rat) - (q11EdgeS005G002082F04LogY ^ 2))))) + ((q11EdgeS005G002082F04LogK : Rat) * L2.lo)) = N3.frac (16691800459688177280428821288181557851134360188956543081478255924263499080877357895365519491794588822335180316491481842039750456990485290417128403319428630405755245038563373) (4627896192002610817676488908882303668098481777055275630235930533344926149616743404949478986996726021006586885718796890505570186736279842742071487417548800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (69720335766672120702850901700452601835634222046131225164893072289949484635634851030128174088244526805820419997550295963955100952750291 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (4411546252204845127959947303745609500981848752597738817500246449938808438418660302353004434790071803820911682072248334780698876479255793075554865445766955008 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((9833597105572334803522812640808120637652998632098575594061616317598664634462526744318538394202037275116686211910561095128689297993160 : Int) * 4411546252204845127959947303745609500981848752597738817500246449938808438418660302353004434790071803820911682072248334780698876479255793075554865445766955008 + (9260374865000976841470582035104565926150204811633823296054081380552690211570838112434548609350121236505780163341920999386145794578052978515625 : Int) * 69720335766672120702850901700452601835634222046131225164893072289949484635634851030128174088244526805820419997550295963955100952750291) * (48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088 : Int) = (6844417023773105759352952872244797137805977093133623442499617641627452412674739799461819531774001017984449838303847536925146911592212115625184863053583634755 : Int) * 69720335766672120702850901700452601835634222046131225164893072289949484635634851030128174088244526805820419997550295963955100952750291 * 4411546252204845127959947303745609500981848752597738817500246449938808438418660302353004434790071803820911682072248334780698876479255793075554865445766955008 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogP6) / ((1 : Rat) - (q11EdgeS005G002082F04LogY ^ 2))))) = N3.frac (6844417023773105759352952872244797137805977093133623442499617641627452412674739799461819531774001017984449838303847536925146911592212115625184863053583634755) (48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1266059805586 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((6844417023773105759352952872244797137805977093133623442499617641627452412674739799461819531774001017984449838303847536925146911592212115625184863053583634755 : Int) * 1266059805586 + (1 : Int) * 48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088) * (48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088 : Int) = (6844417023811434919286904340427031909872224096433739737041254225999628790635993798310089120429646767539292060471142774856470165516091533660953303514317476163 : Int) * 48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088 * 1266059805586 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogP6) / ((1 : Rat) - (q11EdgeS005G002082F04LogY ^ 2))))) + ((q11EdgeS005G002082F04LogUp - q11EdgeS005G002082F04LogDown) / q11EdgeS005G002082F04LogDown)) = N3.frac (6844417023811434919286904340427031909872224096433739737041254225999628790635993798310089120429646767539292060471142774856470165516091533660953303514317476163) (48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G002082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4627896192002610817676488908882303668098481777055275630235930533344926149616743404949478986996726021006586885718796890505570186736279842742071487417548800000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((6844417023811434919286904340427031909872224096433739737041254225999628790635993798310089120429646767539292060471142774856470165516091533660953303514317476163 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088) * (4627896192002610817676488908882303668098481777055275630235930533344926149616743404949478986996726021006586885718796890505570186736279842742071487417548800000000000000000000 : Int) = (16691800459691852063031476368361155096055931577721544390072148423221854526998014835137129619358746844858455994053046508244686190661658345270204155180297108587322963315494867 : Int) * 48527008774253296407559420341201704510800336278575126992502710949326892822605263325883048782690789842030028502794731682587687641271813723831103519903436505088 * 100000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogP6) / ((1 : Rat) - (q11EdgeS005G002082F04LogY ^ 2))))) + ((q11EdgeS005G002082F04LogUp - q11EdgeS005G002082F04LogDown) / q11EdgeS005G002082F04LogDown)) + ((q11EdgeS005G002082F04LogK : Rat) * L2.hi)) = N3.frac (16691800459691852063031476368361155096055931577721544390072148423221854526998014835137129619358746844858455994053046508244686190661658345270204155180297108587322963315494867) (4627896192002610817676488908882303668098481777055275630235930533344926149616743404949478986996726021006586885718796890505570186736279842742071487417548800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4627896192002610817676488908882303668098481777055275630235930533344926149616743404949478986996726021006586885718796890505570186736279842742071487417548800000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3965695843752 : Int) * 4627896192002610817676488908882303668098481777055275630235930533344926149616743404949478986996726021006586885718796890505570186736279842742071487417548800000000000000000000 ≤ (16691800459688177280428821288181557851134360188956543081478255924263499080877357895365519491794588822335180316491481842039750456990485290417128403319428630405755245038563373 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (16691800459688177280428821288181557851134360188956543081478255924263499080877357895365519491794588822335180316491481842039750456990485290417128403319428630405755245038563373 : Int) * 1099511627776 < ((3965695843752 : Int)+1) * 4627896192002610817676488908882303668098481777055275630235930533344926149616743404949478986996726021006586885718796890505570186736279842742071487417548800000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogP6) / ((1 : Rat) - (q11EdgeS005G002082F04LogY ^ 2))))) + ((q11EdgeS005G002082F04LogK : Rat) * L2.lo))) = N3.frac (3965695843752) 1099511627776 := root129_rdn_cert (3965695843752 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4627896192002610817676488908882303668098481777055275630235930533344926149616743404949478986996726021006586885718796890505570186736279842742071487417548800000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3965695843754 : Int)-1) * 4627896192002610817676488908882303668098481777055275630235930533344926149616743404949478986996726021006586885718796890505570186736279842742071487417548800000000000000000000 < (16691800459691852063031476368361155096055931577721544390072148423221854526998014835137129619358746844858455994053046508244686190661658345270204155180297108587322963315494867 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (16691800459691852063031476368361155096055931577721544390072148423221854526998014835137129619358746844858455994053046508244686190661658345270204155180297108587322963315494867 : Int) * 1099511627776 ≤ (3965695843754 : Int) * 4627896192002610817676488908882303668098481777055275630235930533344926149616743404949478986996726021006586885718796890505570186736279842742071487417548800000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogP6) / ((1 : Rat) - (q11EdgeS005G002082F04LogY ^ 2))))) + ((q11EdgeS005G002082F04LogUp - q11EdgeS005G002082F04LogDown) / q11EdgeS005G002082F04LogDown)) + ((q11EdgeS005G002082F04LogK : Rat) * L2.hi))) = N3.frac (3965695843754) 1099511627776 := root129_rup_cert (3965695843754 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G002082F04LogPositive.lo = N3.frac (495711980469) (137438953472) := by simp only [q11EdgeS005G002082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G002082F04LogPositive.hi = N3.frac (1982847921877) (549755813888) := by simp only [q11EdgeS005G002082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3965695843752 : Int) * 137438953472 = (495711980469 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogP6) / ((1 : Rat) - (q11EdgeS005G002082F04LogY ^ 2))))) + ((q11EdgeS005G002082F04LogK : Rat) * L2.lo))) = q11EdgeS005G002082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3965695843754 : Int) * 549755813888 = (1982847921877 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G002082F04LogY * q11EdgeS005G002082F04LogP6) / ((1 : Rat) - (q11EdgeS005G002082F04LogY ^ 2))))) + ((q11EdgeS005G002082F04LogUp - q11EdgeS005G002082F04LogDown) / q11EdgeS005G002082F04LogDown)) + ((q11EdgeS005G002082F04LogK : Rat) * L2.hi))) = q11EdgeS005G002082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G002082F04LogValue : QI := ⟨((495711980469 : Rat) / 137438953472), ((1982847921877 : Rat) / 549755813888)⟩
theorem q11EdgeS005G002082F04LogValue_exact : logI q11EdgeS005G002082F04LogArgument = q11EdgeS005G002082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G002082F04LogArgument q11EdgeS005G002082F04LogK q11EdgeS005G002082F04LogPositive q11EdgeS005G002082F04LogValue q11EdgeS005G002082F04LogK_exact q11EdgeS005G002082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F04LogArgument = N3.frac (8970323771482501254085623143638340965204441) (243446618006775326481245492220636025000000) := by simp only [q11EdgeS005G002082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (243446618006775326481245492220636025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 243446618006775326481245492220636025000000 < (8970323771482501254085623143638340965204441 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G002082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082F04LogPositive.lo = N3.frac (495711980469) (137438953472) := by simp only [q11EdgeS005G002082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G002082F04LogPositive.hi = N3.frac (1982847921877) (549755813888) := by simp only [q11EdgeS005G002082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G002082F04LogValue.lo = N3.frac (495711980469) (137438953472) := by simp only [q11EdgeS005G002082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G002082F04LogValue.hi = N3.frac (1982847921877) (549755813888) := by simp only [q11EdgeS005G002082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (495711980469 : Int) * 137438953472 = (495711980469 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G002082F04LogPositive.lo = q11EdgeS005G002082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1982847921877 : Int) * 549755813888 = (1982847921877 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G002082F04LogPositive.hi = q11EdgeS005G002082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G002082F04AtanMagnitude : Rat := ((2945142299606910544229 : Rat) / 544481961637500000000)
def q11EdgeS005G002082F04AtanReduced : Rat := ((544481961637500000000 : Rat) / 2945142299606910544229)
def q11EdgeS005G002082F04AtanRatio : Rat := ((-767214453056910544229 : Rat) / 12325051160065142176916)
def q11EdgeS005G002082F04AtanDown : Rat := ((-17110704069 : Rat) / 274877906944)
def q11EdgeS005G002082F04AtanUp : Rat := ((-68442816275 : Rat) / 1099511627776)
def q11EdgeS005G002082F04AtanIndex : Nat := 1
theorem q11EdgeS005G002082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G002082F04AtanArgument = q11EdgeS005G002082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G002082F04AtanArgument = N3.frac (2945142299606910544229) (544481961637500000000) := by simp only [q11EdgeS005G002082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 544481961637500000000 ≤ (2945142299606910544229 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G002082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G002082F04AtanMagnitude = N3.frac (2945142299606910544229) (544481961637500000000) := by simp only [q11EdgeS005G002082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2945142299606910544229 : Int) * 544481961637500000000 = (2945142299606910544229 : Int) * 544481961637500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082F04AtanArgument = q11EdgeS005G002082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G002082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G002082F04AtanMagnitude = q11EdgeS005G002082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G002082F04AtanMagnitude = N3.frac (2945142299606910544229) (544481961637500000000) := by simp only [q11EdgeS005G002082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 544481961637500000000 < (2945142299606910544229 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G002082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (544481961637500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2945142299606910544229 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2945142299606910544229 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 544481961637500000000 * (2945142299606910544229 : Int) = (544481961637500000000 : Int) * 1 * (2945142299606910544229 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G002082F04AtanMagnitude) = N3.frac (544481961637500000000) (2945142299606910544229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G002082F04AtanReduced = N3.frac (544481961637500000000) (2945142299606910544229) := by simp only [q11EdgeS005G002082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2945142299606910544229 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2945142299606910544229 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (544481961637500000000 : Int) * 2945142299606910544229 = (544481961637500000000 : Int) * 2945142299606910544229 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G002082F04AtanMagnitude) = q11EdgeS005G002082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G002082F04AtanIndex_exact : atIdx q11EdgeS005G002082F04AtanReduced = q11EdgeS005G002082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G002082F04AtanReduced = N3.frac (544481961637500000000) (2945142299606910544229) := by simp only [q11EdgeS005G002082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2945142299606910544229 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2945142299606910544229 ≤ (544481961637500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G002082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2945142299606910544229 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (544481961637500000000 : Int) * 8 < (3 : Int) * 2945142299606910544229 := by decide +kernel
  have hBridge25 : q11EdgeS005G002082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G002082F04AtanIndex]
theorem q11EdgeS005G002082F04AtanRatio_exact : (q11EdgeS005G002082F04AtanReduced - (q11EdgeS005G002082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G002082F04AtanReduced * ((q11EdgeS005G002082F04AtanIndex : Rat) / 4)) = q11EdgeS005G002082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G002082F04AtanReduced = N3.frac (544481961637500000000) (2945142299606910544229) := by simp only [q11EdgeS005G002082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G002082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G002082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G002082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G002082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2945142299606910544229 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11780569198427642176916 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((544481961637500000000 : Int) * 4 - (1 : Int) * 2945142299606910544229) * (11780569198427642176916 : Int) = (-767214453056910544229 : Int) * 2945142299606910544229 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G002082F04AtanReduced - ((q11EdgeS005G002082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-767214453056910544229) (11780569198427642176916) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2945142299606910544229 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2945142299606910544229 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (544481961637500000000 : Int) * (1 : Int) * (2945142299606910544229 : Int) = (136120490409375000000 : Int) * 2945142299606910544229 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G002082F04AtanReduced * ((q11EdgeS005G002082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (136120490409375000000) (2945142299606910544229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2945142299606910544229 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2945142299606910544229 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2945142299606910544229 + (136120490409375000000 : Int) * 1) * (2945142299606910544229 : Int) = (3081262790016285544229 : Int) * 1 * 2945142299606910544229 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G002082F04AtanReduced * ((q11EdgeS005G002082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3081262790016285544229) (2945142299606910544229) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (11780569198427642176916 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2945142299606910544229 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12325051160065142176916 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3081262790016285544229 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-767214453056910544229 : Int) * 2945142299606910544229 * (12325051160065142176916 : Int) = (-767214453056910544229 : Int) * 11780569198427642176916 * (3081262790016285544229 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G002082F04AtanReduced - ((q11EdgeS005G002082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082F04AtanReduced * ((q11EdgeS005G002082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-767214453056910544229) (12325051160065142176916) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G002082F04AtanRatio = N3.frac (-767214453056910544229) (12325051160065142176916) := by simp only [q11EdgeS005G002082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (12325051160065142176916 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (12325051160065142176916 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-767214453056910544229 : Int) * 12325051160065142176916 = (-767214453056910544229 : Int) * 12325051160065142176916 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G002082F04AtanReduced - ((q11EdgeS005G002082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G002082F04AtanReduced * ((q11EdgeS005G002082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G002082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G002082F04AtanDown_exact : rdn q11EdgeS005G002082F04AtanRatio = q11EdgeS005G002082F04AtanDown := by
  have hBridge1 : q11EdgeS005G002082F04AtanRatio = N3.frac (-767214453056910544229) (12325051160065142176916) := by simp only [q11EdgeS005G002082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12325051160065142176916 : Nat) := by decide +kernel
  have hInt3 : (-68442816276 : Int) * 12325051160065142176916 ≤ (-767214453056910544229 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-767214453056910544229 : Int) * 1099511627776 < ((-68442816276 : Int)+1) * 12325051160065142176916 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G002082F04AtanRatio) = N3.frac (-68442816276) 1099511627776 := root129_rdn_cert (-68442816276 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082F04AtanDown = N3.frac (-17110704069) (274877906944) := by simp only [q11EdgeS005G002082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-68442816276 : Int) * 274877906944 = (-17110704069 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G002082F04AtanRatio) = q11EdgeS005G002082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G002082F04AtanUp_exact : rup q11EdgeS005G002082F04AtanRatio = q11EdgeS005G002082F04AtanUp := by
  have hBridge1 : q11EdgeS005G002082F04AtanRatio = N3.frac (-767214453056910544229) (12325051160065142176916) := by simp only [q11EdgeS005G002082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (12325051160065142176916 : Nat) := by decide +kernel
  have hInt3 : ((-68442816275 : Int)-1) * 12325051160065142176916 < (-767214453056910544229 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-767214453056910544229 : Int) * 1099511627776 ≤ (-68442816275 : Int) * 12325051160065142176916 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G002082F04AtanRatio) = N3.frac (-68442816275) 1099511627776 := root129_rup_cert (-68442816275 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G002082F04AtanUp = N3.frac (-68442816275) (1099511627776) := by simp only [q11EdgeS005G002082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-68442816275 : Int) * 1099511627776 = (-68442816275 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G002082F04AtanRatio) = q11EdgeS005G002082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G002082F04AtanH0 : Rat := ((946889014288001140586659010548087377979585506057052583808381169536412738064649143127290237163147162660437243906387317 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G002082F04AtanH1 : Rat := ((12519048736308436914039126226055800553608390746043963523852519511959790947333153501024844623689 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G002082F04AtanH2 : Rat := ((33123000360407310034221674020463357304577836479470730994769449330964037 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G002082F04AtanH3 : Rat := ((62610236407844075660513146207956459773708846615 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G002082F04AtanH4 : Rat := ((828501515241425519199647 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G002082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G002082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G002082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G002082F04AtanP1 : Rat := ((292776193736893156761 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G002082F04AtanP2 : Rat := ((85717899619062795711487106227191720011121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G002082F04AtanP3 : Rat := ((25096160385590289197559624233911571563482171457309207716339081 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G002082F04AtanP4 : Rat := ((7347558315103725778148514856891800500247422218985189493755613853263598236363676641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G002082F04AtanP5 : Rat := ((2151190156755928674744603602217071430156842862582458023866173608295922706920827357078669614622726919801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G002082F04AtanP6 : Rat := ((629817266099271332976327002085910696817735550739015079163660672383472015577782967363893184529608530195465663579212967924561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G002082F04AtanH6_exact : hsum (-q11EdgeS005G002082F04AtanDown ^ 2) 6 0 = q11EdgeS005G002082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G002082F04AtanDown = N3.frac (-17110704069) (274877906944) := by simp only [q11EdgeS005G002082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17110704069 : Int) * (-17110704069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (292776193736893156761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F04AtanDown ^ 2) = (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) := pow_two q11EdgeS005G002082F04AtanDown
  have hBridge8 : (q11EdgeS005G002082F04AtanDown ^ 2) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F04AtanDown ^ 2)) = N3.frac (-292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G002082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G002082F04AtanH5_exact : hsum (-q11EdgeS005G002082F04AtanDown ^ 2) 5 1 = q11EdgeS005G002082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G002082F04AtanDown = N3.frac (-17110704069) (274877906944) := by simp only [q11EdgeS005G002082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17110704069 : Int) * (-17110704069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (292776193736893156761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F04AtanDown ^ 2) = (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) := pow_two q11EdgeS005G002082F04AtanDown
  have hBridge8 : (q11EdgeS005G002082F04AtanDown ^ 2) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F04AtanDown ^ 2)) = N3.frac (-292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G002082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-292776193736893156761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH6)) = q11EdgeS005G002082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F04AtanDown ^ 2) 5 0 q11EdgeS005G002082F04AtanH6 q11EdgeS005G002082F04AtanH5 q11EdgeS005G002082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_045ec60bb8bcaddb : q11EdgeS005G002082F04AtanH4 = N3.frac (828501515241425519199647) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F04AtanH4_exact : hsum (-q11EdgeS005G002082F04AtanDown ^ 2) 4 2 = q11EdgeS005G002082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G002082F04AtanDown = N3.frac (-17110704069) (274877906944) := by simp only [q11EdgeS005G002082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17110704069 : Int) * (-17110704069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (292776193736893156761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F04AtanDown ^ 2) = (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) := pow_two q11EdgeS005G002082F04AtanDown
  have hBridge8 : (q11EdgeS005G002082F04AtanDown ^ 2) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F04AtanDown ^ 2)) = N3.frac (-292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F04AtanH4 = N3.frac (828501515241425519199647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_045ec60bb8bcaddb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G002082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-292776193736893156761 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-292776193736893156761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH5) = N3.frac (-292776193736893156761) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-292776193736893156761 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828501515241425519199647 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH5)) = N3.frac (828501515241425519199647) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828501515241425519199647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828501515241425519199647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH5)) = q11EdgeS005G002082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F04AtanDown ^ 2) 4 1 q11EdgeS005G002082F04AtanH5 q11EdgeS005G002082F04AtanH4 q11EdgeS005G002082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4510d5346a00e744 : q11EdgeS005G002082F04AtanH3 = N3.frac (62610236407844075660513146207956459773708846615) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F04AtanH3_exact : hsum (-q11EdgeS005G002082F04AtanDown ^ 2) 3 3 = q11EdgeS005G002082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G002082F04AtanDown = N3.frac (-17110704069) (274877906944) := by simp only [q11EdgeS005G002082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17110704069 : Int) * (-17110704069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (292776193736893156761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F04AtanDown ^ 2) = (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) := pow_two q11EdgeS005G002082F04AtanDown
  have hBridge8 : (q11EdgeS005G002082F04AtanDown ^ 2) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F04AtanDown ^ 2)) = N3.frac (-292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F04AtanH3 = N3.frac (62610236407844075660513146207956459773708846615) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4510d5346a00e744
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F04AtanH4 = N3.frac (828501515241425519199647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_045ec60bb8bcaddb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-292776193736893156761 : Int) * (828501515241425519199647 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-26951724459737015150205206831618032447429263 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH4) = N3.frac (-26951724459737015150205206831618032447429263) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-26951724459737015150205206831618032447429263 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62610236407844075660513146207956459773708846615 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH4)) = N3.frac (62610236407844075660513146207956459773708846615) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62610236407844075660513146207956459773708846615 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62610236407844075660513146207956459773708846615 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH4)) = q11EdgeS005G002082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F04AtanDown ^ 2) 3 2 q11EdgeS005G002082F04AtanH4 q11EdgeS005G002082F04AtanH3 q11EdgeS005G002082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8e9dc2e963353ed7 : q11EdgeS005G002082F04AtanH2 = N3.frac (33123000360407310034221674020463357304577836479470730994769449330964037) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F04AtanH2_exact : hsum (-q11EdgeS005G002082F04AtanDown ^ 2) 2 4 = q11EdgeS005G002082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G002082F04AtanDown = N3.frac (-17110704069) (274877906944) := by simp only [q11EdgeS005G002082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17110704069 : Int) * (-17110704069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (292776193736893156761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F04AtanDown ^ 2) = (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) := pow_two q11EdgeS005G002082F04AtanDown
  have hBridge8 : (q11EdgeS005G002082F04AtanDown ^ 2) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F04AtanDown ^ 2)) = N3.frac (-292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F04AtanH2 = N3.frac (33123000360407310034221674020463357304577836479470730994769449330964037) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8e9dc2e963353ed7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F04AtanH3 = N3.frac (62610236407844075660513146207956459773708846615) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4510d5346a00e744
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-292776193736893156761 : Int) * (62610236407844075660513146207956459773708846615 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-18330786704455638561617713348965537068625089819850860390039699214015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH3) = N3.frac (-18330786704455638561617713348965537068625089819850860390039699214015) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-18330786704455638561617713348965537068625089819850860390039699214015 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33123000360407310034221674020463357304577836479470730994769449330964037 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH3)) = N3.frac (33123000360407310034221674020463357304577836479470730994769449330964037) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33123000360407310034221674020463357304577836479470730994769449330964037 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33123000360407310034221674020463357304577836479470730994769449330964037 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH3)) = q11EdgeS005G002082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F04AtanDown ^ 2) 2 3 q11EdgeS005G002082F04AtanH3 q11EdgeS005G002082F04AtanH2 q11EdgeS005G002082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_93f15cf5e5cebcf7 : q11EdgeS005G002082F04AtanH1 = N3.frac (12519048736308436914039126226055800553608390746043963523852519511959790947333153501024844623689) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F04AtanH1_exact : hsum (-q11EdgeS005G002082F04AtanDown ^ 2) 1 5 = q11EdgeS005G002082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G002082F04AtanDown = N3.frac (-17110704069) (274877906944) := by simp only [q11EdgeS005G002082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17110704069 : Int) * (-17110704069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (292776193736893156761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F04AtanDown ^ 2) = (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) := pow_two q11EdgeS005G002082F04AtanDown
  have hBridge8 : (q11EdgeS005G002082F04AtanDown ^ 2) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F04AtanDown ^ 2)) = N3.frac (-292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F04AtanH1 = N3.frac (12519048736308436914039126226055800553608390746043963523852519511959790947333153501024844623689) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_93f15cf5e5cebcf7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F04AtanH2 = N3.frac (33123000360407310034221674020463357304577836479470730994769449330964037) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8e9dc2e963353ed7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-292776193736893156761 : Int) * (33123000360407310034221674020463357304577836479470730994769449330964037 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-9697625970665792458166404848656306156218186312734593355368552021065953069666869688294404157 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH2) = N3.frac (-9697625970665792458166404848656306156218186312734593355368552021065953069666869688294404157) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-9697625970665792458166404848656306156218186312734593355368552021065953069666869688294404157 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12519048736308436914039126226055800553608390746043963523852519511959790947333153501024844623689 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH2)) = N3.frac (12519048736308436914039126226055800553608390746043963523852519511959790947333153501024844623689) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12519048736308436914039126226055800553608390746043963523852519511959790947333153501024844623689 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12519048736308436914039126226055800553608390746043963523852519511959790947333153501024844623689 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH2)) = q11EdgeS005G002082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F04AtanDown ^ 2) 1 4 q11EdgeS005G002082F04AtanH2 q11EdgeS005G002082F04AtanH1 q11EdgeS005G002082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_58fa7fc5e006c600 : q11EdgeS005G002082F04AtanH0 = N3.frac (946889014288001140586659010548087377979585506057052583808381169536412738064649143127290237163147162660437243906387317) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F04AtanH0_exact : hsum (-q11EdgeS005G002082F04AtanDown ^ 2) 0 6 = q11EdgeS005G002082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G002082F04AtanDown = N3.frac (-17110704069) (274877906944) := by simp only [q11EdgeS005G002082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-17110704069 : Int) * (-17110704069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (292776193736893156761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G002082F04AtanDown ^ 2) = (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) := pow_two q11EdgeS005G002082F04AtanDown
  have hBridge8 : (q11EdgeS005G002082F04AtanDown ^ 2) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G002082F04AtanDown ^ 2)) = N3.frac (-292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G002082F04AtanH0 = N3.frac (946889014288001140586659010548087377979585506057052583808381169536412738064649143127290237163147162660437243906387317) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_58fa7fc5e006c600
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G002082F04AtanH1 = N3.frac (12519048736308436914039126226055800553608390746043963523852519511959790947333153501024844623689) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_93f15cf5e5cebcf7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-292776193736893156761 : Int) * (12519048736308436914039126226055800553608390746043963523852519511959790947333153501024844623689 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1221759812741015458805391861618329205145720138522226639124640503249942062002487209865544595021119946472242110370443 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH1) = N3.frac (-1221759812741015458805391861618329205145720138522226639124640503249942062002487209865544595021119946472242110370443) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1221759812741015458805391861618329205145720138522226639124640503249942062002487209865544595021119946472242110370443 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946889014288001140586659010548087377979585506057052583808381169536412738064649143127290237163147162660437243906387317 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH1)) = N3.frac (946889014288001140586659010548087377979585506057052583808381169536412738064649143127290237163147162660437243906387317) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946889014288001140586659010548087377979585506057052583808381169536412738064649143127290237163147162660437243906387317 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946889014288001140586659010548087377979585506057052583808381169536412738064649143127290237163147162660437243906387317 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G002082F04AtanDown ^ 2)) * q11EdgeS005G002082F04AtanH1)) = q11EdgeS005G002082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G002082F04AtanDown ^ 2) 0 5 q11EdgeS005G002082F04AtanH1 q11EdgeS005G002082F04AtanH0 q11EdgeS005G002082F04AtanH1_exact hBridge33
theorem q11EdgeS005G002082F04AtanP0_exact : (q11EdgeS005G002082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G002082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G002082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G002082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ebb4c45386ae73d6 : q11EdgeS005G002082F04AtanP1 = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F04AtanP1_exact : (q11EdgeS005G002082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G002082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G002082F04AtanP1 = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ebb4c45386ae73d6
  have hBridge2 : q11EdgeS005G002082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G002082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G002082F04AtanDown = N3.frac (-17110704069) (274877906944) := by simp only [q11EdgeS005G002082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17110704069 : Int) * (-17110704069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (292776193736893156761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F04AtanDown ^ 2) = (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) := pow_two q11EdgeS005G002082F04AtanDown
  have hBridge10 : (q11EdgeS005G002082F04AtanDown ^ 2) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (292776193736893156761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (292776193736893156761 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F04AtanP0 * (q11EdgeS005G002082F04AtanDown ^ 2)) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (292776193736893156761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (292776193736893156761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F04AtanP0 * (q11EdgeS005G002082F04AtanDown ^ 2)) = q11EdgeS005G002082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F04AtanDown ^ 2) 0 q11EdgeS005G002082F04AtanP0 q11EdgeS005G002082F04AtanP1 q11EdgeS005G002082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_888bfee4d036ac50 : q11EdgeS005G002082F04AtanP2 = N3.frac (85717899619062795711487106227191720011121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F04AtanP2_exact : (q11EdgeS005G002082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G002082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G002082F04AtanP2 = N3.frac (85717899619062795711487106227191720011121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_888bfee4d036ac50
  have hBridge2 : q11EdgeS005G002082F04AtanP1 = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ebb4c45386ae73d6
  have hBridge3 : q11EdgeS005G002082F04AtanDown = N3.frac (-17110704069) (274877906944) := by simp only [q11EdgeS005G002082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17110704069 : Int) * (-17110704069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (292776193736893156761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F04AtanDown ^ 2) = (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) := pow_two q11EdgeS005G002082F04AtanDown
  have hBridge10 : (q11EdgeS005G002082F04AtanDown ^ 2) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (292776193736893156761 : Int) * (292776193736893156761 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (85717899619062795711487106227191720011121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F04AtanP1 * (q11EdgeS005G002082F04AtanDown ^ 2)) = N3.frac (85717899619062795711487106227191720011121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85717899619062795711487106227191720011121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (85717899619062795711487106227191720011121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F04AtanP1 * (q11EdgeS005G002082F04AtanDown ^ 2)) = q11EdgeS005G002082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F04AtanDown ^ 2) 1 q11EdgeS005G002082F04AtanP1 q11EdgeS005G002082F04AtanP2 q11EdgeS005G002082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f1d073d840844751 : q11EdgeS005G002082F04AtanP3 = N3.frac (25096160385590289197559624233911571563482171457309207716339081) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F04AtanP3_exact : (q11EdgeS005G002082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G002082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G002082F04AtanP3 = N3.frac (25096160385590289197559624233911571563482171457309207716339081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f1d073d840844751
  have hBridge2 : q11EdgeS005G002082F04AtanP2 = N3.frac (85717899619062795711487106227191720011121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_888bfee4d036ac50
  have hBridge3 : q11EdgeS005G002082F04AtanDown = N3.frac (-17110704069) (274877906944) := by simp only [q11EdgeS005G002082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17110704069 : Int) * (-17110704069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (292776193736893156761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F04AtanDown ^ 2) = (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) := pow_two q11EdgeS005G002082F04AtanDown
  have hBridge10 : (q11EdgeS005G002082F04AtanDown ^ 2) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85717899619062795711487106227191720011121 : Int) * (292776193736893156761 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (25096160385590289197559624233911571563482171457309207716339081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F04AtanP2 * (q11EdgeS005G002082F04AtanDown ^ 2)) = N3.frac (25096160385590289197559624233911571563482171457309207716339081) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25096160385590289197559624233911571563482171457309207716339081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (25096160385590289197559624233911571563482171457309207716339081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F04AtanP2 * (q11EdgeS005G002082F04AtanDown ^ 2)) = q11EdgeS005G002082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F04AtanDown ^ 2) 2 q11EdgeS005G002082F04AtanP2 q11EdgeS005G002082F04AtanP3 q11EdgeS005G002082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_95ab3fa16ae1724d : q11EdgeS005G002082F04AtanP4 = N3.frac (7347558315103725778148514856891800500247422218985189493755613853263598236363676641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F04AtanP4_exact : (q11EdgeS005G002082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G002082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G002082F04AtanP4 = N3.frac (7347558315103725778148514856891800500247422218985189493755613853263598236363676641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_95ab3fa16ae1724d
  have hBridge2 : q11EdgeS005G002082F04AtanP3 = N3.frac (25096160385590289197559624233911571563482171457309207716339081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f1d073d840844751
  have hBridge3 : q11EdgeS005G002082F04AtanDown = N3.frac (-17110704069) (274877906944) := by simp only [q11EdgeS005G002082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17110704069 : Int) * (-17110704069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (292776193736893156761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F04AtanDown ^ 2) = (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) := pow_two q11EdgeS005G002082F04AtanDown
  have hBridge10 : (q11EdgeS005G002082F04AtanDown ^ 2) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25096160385590289197559624233911571563482171457309207716339081 : Int) * (292776193736893156761 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (7347558315103725778148514856891800500247422218985189493755613853263598236363676641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F04AtanP3 * (q11EdgeS005G002082F04AtanDown ^ 2)) = N3.frac (7347558315103725778148514856891800500247422218985189493755613853263598236363676641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7347558315103725778148514856891800500247422218985189493755613853263598236363676641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (7347558315103725778148514856891800500247422218985189493755613853263598236363676641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F04AtanP3 * (q11EdgeS005G002082F04AtanDown ^ 2)) = q11EdgeS005G002082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F04AtanDown ^ 2) 3 q11EdgeS005G002082F04AtanP3 q11EdgeS005G002082F04AtanP4 q11EdgeS005G002082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dbbf913b9d865908 : q11EdgeS005G002082F04AtanP5 = N3.frac (2151190156755928674744603602217071430156842862582458023866173608295922706920827357078669614622726919801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F04AtanP5_exact : (q11EdgeS005G002082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G002082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G002082F04AtanP5 = N3.frac (2151190156755928674744603602217071430156842862582458023866173608295922706920827357078669614622726919801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dbbf913b9d865908
  have hBridge2 : q11EdgeS005G002082F04AtanP4 = N3.frac (7347558315103725778148514856891800500247422218985189493755613853263598236363676641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_95ab3fa16ae1724d
  have hBridge3 : q11EdgeS005G002082F04AtanDown = N3.frac (-17110704069) (274877906944) := by simp only [q11EdgeS005G002082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17110704069 : Int) * (-17110704069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (292776193736893156761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F04AtanDown ^ 2) = (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) := pow_two q11EdgeS005G002082F04AtanDown
  have hBridge10 : (q11EdgeS005G002082F04AtanDown ^ 2) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7347558315103725778148514856891800500247422218985189493755613853263598236363676641 : Int) * (292776193736893156761 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2151190156755928674744603602217071430156842862582458023866173608295922706920827357078669614622726919801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F04AtanP4 * (q11EdgeS005G002082F04AtanDown ^ 2)) = N3.frac (2151190156755928674744603602217071430156842862582458023866173608295922706920827357078669614622726919801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2151190156755928674744603602217071430156842862582458023866173608295922706920827357078669614622726919801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2151190156755928674744603602217071430156842862582458023866173608295922706920827357078669614622726919801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F04AtanP4 * (q11EdgeS005G002082F04AtanDown ^ 2)) = q11EdgeS005G002082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F04AtanDown ^ 2) 4 q11EdgeS005G002082F04AtanP4 q11EdgeS005G002082F04AtanP5 q11EdgeS005G002082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f2c16fe028f26813 : q11EdgeS005G002082F04AtanP6 = N3.frac (629817266099271332976327002085910696817735550739015079163660672383472015577782967363893184529608530195465663579212967924561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F04AtanP6_exact : (q11EdgeS005G002082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G002082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G002082F04AtanP6 = N3.frac (629817266099271332976327002085910696817735550739015079163660672383472015577782967363893184529608530195465663579212967924561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f2c16fe028f26813
  have hBridge2 : q11EdgeS005G002082F04AtanP5 = N3.frac (2151190156755928674744603602217071430156842862582458023866173608295922706920827357078669614622726919801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dbbf913b9d865908
  have hBridge3 : q11EdgeS005G002082F04AtanDown = N3.frac (-17110704069) (274877906944) := by simp only [q11EdgeS005G002082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-17110704069 : Int) * (-17110704069 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (292776193736893156761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G002082F04AtanDown ^ 2) = (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanDown) := pow_two q11EdgeS005G002082F04AtanDown
  have hBridge10 : (q11EdgeS005G002082F04AtanDown ^ 2) = N3.frac (292776193736893156761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2151190156755928674744603602217071430156842862582458023866173608295922706920827357078669614622726919801 : Int) * (292776193736893156761 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (629817266099271332976327002085910696817735550739015079163660672383472015577782967363893184529608530195465663579212967924561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G002082F04AtanP5 * (q11EdgeS005G002082F04AtanDown ^ 2)) = N3.frac (629817266099271332976327002085910696817735550739015079163660672383472015577782967363893184529608530195465663579212967924561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (629817266099271332976327002085910696817735550739015079163660672383472015577782967363893184529608530195465663579212967924561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (629817266099271332976327002085910696817735550739015079163660672383472015577782967363893184529608530195465663579212967924561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G002082F04AtanP5 * (q11EdgeS005G002082F04AtanDown ^ 2)) = q11EdgeS005G002082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G002082F04AtanDown ^ 2) 5 q11EdgeS005G002082F04AtanP5 q11EdgeS005G002082F04AtanP6 q11EdgeS005G002082F04AtanP5_exact hBridge19
def q11EdgeS005G002082F04AtanSeries : QI := ⟨((-15914389420318098087047840296357255429787191856406469337067530063758240955190899301628889527821934831293829818671411827967553505220780925286604272233429 : Rat) / (5005 * 2 ^ 494)), ((-15914389420085268808886491013308024605963423489170302276825328007752494499124903331754486028332236946287983590002781360695589054044296876741587866817579 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G002082F04AtanShifted : QI := ⟨((4462961713145470495627604836294210940179904268023229093354173209206158323133625570746256264167133946075264981488651630311524489755671137367594021496634979991454666299 : Rat) / (477313995361328125 * 2 ^ 494)), ((4462961713167674825945419475654208380821356944629942268187812947863124490421081798088450766624143882847187826522915137615844378978370325685970733527759084229702267333 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G002082F04AtanPositive : QI := ⟨((33884966311595354540741468775162650852772306982838924765346406460623521847526335919104460586255140855797234641685446021831701784321859275722245577308805986689965280827 : Rat) / (477313995361328125 * 2 ^ 494)), ((33884966311617558871181348660572113458398641644876222294557169118843286300829808401000756538343345534199642893327778101914575843780985340193682579326452261771634618821 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G002082F04AtanValue : QI := ⟨((1526106556623 : Rat) / 1099511627776), ((1526106556625 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9c6b61f9997e8302 : q11EdgeS005G002082F04AtanSeries.lo = N3.frac (-15914389420318098087047840296357255429787191856406469337067530063758240955190899301628889527821934831293829818671411827967553505220780925286604272233429) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_afbe6a384d949001 : q11EdgeS005G002082F04AtanSeries.hi = N3.frac (-15914389420085268808886491013308024605963423489170302276825328007752494499124903331754486028332236946287983590002781360695589054044296876741587866817579) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F04AtanSeries_exact : atser q11EdgeS005G002082F04AtanRatio = q11EdgeS005G002082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G002082F04AtanRatio q11EdgeS005G002082F04AtanDown q11EdgeS005G002082F04AtanUp q11EdgeS005G002082F04AtanH0 q11EdgeS005G002082F04AtanP6 q11EdgeS005G002082F04AtanSeries
    q11EdgeS005G002082F04AtanDown_exact q11EdgeS005G002082F04AtanUp_exact q11EdgeS005G002082F04AtanH0_exact q11EdgeS005G002082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F04AtanDown = N3.frac (-17110704069) (274877906944) := by simp only [q11EdgeS005G002082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G002082F04AtanUp = N3.frac (-68442816275) (1099511627776) := by simp only [q11EdgeS005G002082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G002082F04AtanH0 = N3.frac (946889014288001140586659010548087377979585506057052583808381169536412738064649143127290237163147162660437243906387317) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_58fa7fc5e006c600
  have hBridge7 : q11EdgeS005G002082F04AtanP6 = N3.frac (629817266099271332976327002085910696817735550739015079163660672383472015577782967363893184529608530195465663579212967924561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f2c16fe028f26813
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-17110704069 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G002082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-17110704069 : Int) * (946889014288001140586659010548087377979585506057052583808381169536412738064649143127290237163147162660437243906387317 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-16201937709669100254112787378900672618562834717423833791917031193889676280866223278365488445971437172979748414628166920081892873 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanH0) = N3.frac (-16201937709669100254112787378900672618562834717423833791917031193889676280866223278365488445971437172979748414628166920081892873) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G002082F04AtanDown) = N3.frac (17110704069) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-17110704069) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (17110704069 : Int) * (629817266099271332976327002085910696817735550739015079163660672383472015577782967363893184529608530195465663579212967924561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (10776616857771257755093092315265963647609853039396021272098005783887150545294402405672261316212140528592663695154624434084352387738709 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G002082F04AtanDown) * q11EdgeS005G002082F04AtanP6) = N3.frac (10776616857771257755093092315265963647609853039396021272098005783887150545294402405672261316212140528592663695154624434084352387738709) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (10776616857771257755093092315265963647609853039396021272098005783887150545294402405672261316212140528592663695154624434084352387738709 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (10776616857771257755093092315265963647609853039396021272098005783887150545294402405672261316212140528592663695154624434084352387738709 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G002082F04AtanDown) * q11EdgeS005G002082F04AtanP6) / (13 : Rat)) = N3.frac (10776616857771257755093092315265963647609853039396021272098005783887150545294402405672261316212140528592663695154624434084352387738709) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-16201937709669100254112787378900672618562834717423833791917031193889676280866223278365488445971437172979748414628166920081892873 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (10776616857771257755093092315265963647609853039396021272098005783887150545294402405672261316212140528592663695154624434084352387738709 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-15914389420318098087047840296357255429787191856406469337067530063758240955190899301628889527821934831293829818671411827967553505220780925286604272233429 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanH0) - (((-q11EdgeS005G002082F04AtanDown) * q11EdgeS005G002082F04AtanP6) / (13 : Rat))) = N3.frac (-15914389420318098087047840296357255429787191856406469337067530063758240955190899301628889527821934831293829818671411827967553505220780925286604272233429) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-16201937709669100254112787378900672618562834717423833791917031193889676280866223278365488445971437172979748414628166920081892873 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (10776616857771257755093092315265963647609853039396021272098005783887150545294402405672261316212140528592663695154624434084352387738709 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-15914389420318089789052859812488784008106109101614460677480689728821861439726445708522969651132082463652616335323204811616508236159966680335265713427499 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanH0) + (((-q11EdgeS005G002082F04AtanDown) * q11EdgeS005G002082F04AtanP6) / (13 : Rat))) = N3.frac (-15914389420318089789052859812488784008106109101614460677480689728821861439726445708522969651132082463652616335323204811616508236159966680335265713427499) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-68442816275 : Int) * 274877906944 - (-17110704069 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G002082F04AtanUp - q11EdgeS005G002082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-15914389420318089789052859812488784008106109101614460677480689728821861439726445708522969651132082463652616335323204811616508236159966680335265713427499 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-15914389420085268808886491013308024605963423489170302276825328007752494499124903331754486028332236946287983590002781360695589054044296876741587866817579 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanH0) + (((-q11EdgeS005G002082F04AtanDown) * q11EdgeS005G002082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G002082F04AtanUp - q11EdgeS005G002082F04AtanDown)) = N3.frac (-15914389420085268808886491013308024605963423489170302276825328007752494499124903331754486028332236946287983590002781360695589054044296876741587866817579) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G002082F04AtanSeries.lo = N3.frac (-15914389420318098087047840296357255429787191856406469337067530063758240955190899301628889527821934831293829818671411827967553505220780925286604272233429) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9c6b61f9997e8302
  have hBridge53 : q11EdgeS005G002082F04AtanSeries.hi = N3.frac (-15914389420085268808886491013308024605963423489170302276825328007752494499124903331754486028332236946287983590002781360695589054044296876741587866817579) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_afbe6a384d949001
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-15914389420318098087047840296357255429787191856406469337067530063758240955190899301628889527821934831293829818671411827967553505220780925286604272233429 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-15914389420318098087047840296357255429787191856406469337067530063758240955190899301628889527821934831293829818671411827967553505220780925286604272233429 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanH0) - (((-q11EdgeS005G002082F04AtanDown) * q11EdgeS005G002082F04AtanP6) / (13 : Rat))) = q11EdgeS005G002082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-15914389420085268808886491013308024605963423489170302276825328007752494499124903331754486028332236946287983590002781360695589054044296876741587866817579 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-15914389420085268808886491013308024605963423489170302276825328007752494499124903331754486028332236946287983590002781360695589054044296876741587866817579 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G002082F04AtanDown * q11EdgeS005G002082F04AtanH0) + (((-q11EdgeS005G002082F04AtanDown) * q11EdgeS005G002082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G002082F04AtanUp - q11EdgeS005G002082F04AtanDown)) = q11EdgeS005G002082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_756c1b92beb978c3 : q11EdgeS005G002082F04AtanShifted.lo = N3.frac (4462961713145470495627604836294210940179904268023229093354173209206158323133625570746256264167133946075264981488651630311524489755671137367594021496634979991454666299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a74811b05152c7b : q11EdgeS005G002082F04AtanShifted.hi = N3.frac (4462961713167674825945419475654208380821356944629942268187812947863124490421081798088450766624143882847187826522915137615844378978370325685970733527759084229702267333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F04AtanShifted_exact : atanS q11EdgeS005G002082F04AtanReduced = q11EdgeS005G002082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G002082F04AtanReduced q11EdgeS005G002082F04AtanRatio q11EdgeS005G002082F04AtanIndex q11EdgeS005G002082F04AtanSeries q11EdgeS005G002082F04AtanShifted
    q11EdgeS005G002082F04AtanIndex_exact q11EdgeS005G002082F04AtanRatio_exact q11EdgeS005G002082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G002082F04AtanSeries.lo = N3.frac (-15914389420318098087047840296357255429787191856406469337067530063758240955190899301628889527821934831293829818671411827967553505220780925286604272233429) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9c6b61f9997e8302
  have hBridge9 : q11EdgeS005G002082F04AtanSeries.hi = N3.frac (-15914389420085268808886491013308024605963423489170302276825328007752494499124903331754486028332236946287983590002781360695589054044296876741587866817579) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_afbe6a384d949001
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-15914389420318098087047840296357255429787191856406469337067530063758240955190899301628889527821934831293829818671411827967553505220780925286604272233429 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (4462961713145470495627604836294210940179904268023229093354173209206158323133625570746256264167133946075264981488651630311524489755671137367594021496634979991454666299 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G002082F04AtanSeries.lo) = N3.frac (4462961713145470495627604836294210940179904268023229093354173209206158323133625570746256264167133946075264981488651630311524489755671137367594021496634979991454666299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-15914389420085268808886491013308024605963423489170302276825328007752494499124903331754486028332236946287983590002781360695589054044296876741587866817579 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (4462961713167674825945419475654208380821356944629942268187812947863124490421081798088450766624143882847187826522915137615844378978370325685970733527759084229702267333 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G002082F04AtanSeries.hi) = N3.frac (4462961713167674825945419475654208380821356944629942268187812947863124490421081798088450766624143882847187826522915137615844378978370325685970733527759084229702267333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G002082F04AtanShifted.lo = N3.frac (4462961713145470495627604836294210940179904268023229093354173209206158323133625570746256264167133946075264981488651630311524489755671137367594021496634979991454666299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_756c1b92beb978c3
  have hBridge21 : q11EdgeS005G002082F04AtanShifted.hi = N3.frac (4462961713167674825945419475654208380821356944629942268187812947863124490421081798088450766624143882847187826522915137615844378978370325685970733527759084229702267333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a74811b05152c7b
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (4462961713145470495627604836294210940179904268023229093354173209206158323133625570746256264167133946075264981488651630311524489755671137367594021496634979991454666299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (4462961713145470495627604836294210940179904268023229093354173209206158323133625570746256264167133946075264981488651630311524489755671137367594021496634979991454666299 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G002082F04AtanSeries.lo) = q11EdgeS005G002082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (4462961713167674825945419475654208380821356944629942268187812947863124490421081798088450766624143882847187826522915137615844378978370325685970733527759084229702267333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (4462961713167674825945419475654208380821356944629942268187812947863124490421081798088450766624143882847187826522915137615844378978370325685970733527759084229702267333 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G002082F04AtanSeries.hi) = q11EdgeS005G002082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G002082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cfddd759d9dc175a : q11EdgeS005G002082F04AtanPositive.lo = N3.frac (33884966311595354540741468775162650852772306982838924765346406460623521847526335919104460586255140855797234641685446021831701784321859275722245577308805986689965280827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70858345cf393a9f : q11EdgeS005G002082F04AtanPositive.hi = N3.frac (33884966311617558871181348660572113458398641644876222294557169118843286300829808401000756538343345534199642893327778101914575843780985340193682579326452261771634618821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G002082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G002082F04AtanPositive_exact : atanP q11EdgeS005G002082F04AtanMagnitude = q11EdgeS005G002082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G002082F04AtanMagnitude q11EdgeS005G002082F04AtanReduced q11EdgeS005G002082F04AtanShifted q11EdgeS005G002082F04AtanPositive
    q11EdgeS005G002082F04AtanReduced_exact q11EdgeS005G002082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F04AtanMagnitude = N3.frac (2945142299606910544229) (544481961637500000000) := by simp only [q11EdgeS005G002082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 544481961637500000000 < (2945142299606910544229 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G002082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G002082F04AtanShifted.lo = N3.frac (4462961713145470495627604836294210940179904268023229093354173209206158323133625570746256264167133946075264981488651630311524489755671137367594021496634979991454666299) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_756c1b92beb978c3
  have hBridge24 : q11EdgeS005G002082F04AtanShifted.hi = N3.frac (4462961713167674825945419475654208380821356944629942268187812947863124490421081798088450766624143882847187826522915137615844378978370325685970733527759084229702267333) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a74811b05152c7b
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (4462961713167674825945419475654208380821356944629942268187812947863124490421081798088450766624143882847187826522915137615844378978370325685970733527759084229702267333 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (33884966311595354540741468775162650852772306982838924765346406460623521847526335919104460586255140855797234641685446021831701784321859275722245577308805986689965280827 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G002082F04AtanShifted.hi) = N3.frac (33884966311595354540741468775162650852772306982838924765346406460623521847526335919104460586255140855797234641685446021831701784321859275722245577308805986689965280827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) - (4462961713145470495627604836294210940179904268023229093354173209206158323133625570746256264167133946075264981488651630311524489755671137367594021496634979991454666299 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (33884966311617558871181348660572113458398641644876222294557169118843286300829808401000756538343345534199642893327778101914575843780985340193682579326452261771634618821 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G002082F04AtanShifted.lo) = N3.frac (33884966311617558871181348660572113458398641644876222294557169118843286300829808401000756538343345534199642893327778101914575843780985340193682579326452261771634618821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G002082F04AtanPositive.lo = N3.frac (33884966311595354540741468775162650852772306982838924765346406460623521847526335919104460586255140855797234641685446021831701784321859275722245577308805986689965280827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cfddd759d9dc175a
  have hBridge46 : q11EdgeS005G002082F04AtanPositive.hi = N3.frac (33884966311617558871181348660572113458398641644876222294557169118843286300829808401000756538343345534199642893327778101914575843780985340193682579326452261771634618821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_70858345cf393a9f
  have hInt47 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (33884966311595354540741468775162650852772306982838924765346406460623521847526335919104460586255140855797234641685446021831701784321859275722245577308805986689965280827 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (33884966311595354540741468775162650852772306982838924765346406460623521847526335919104460586255140855797234641685446021831701784321859275722245577308805986689965280827 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G002082F04AtanShifted.hi) = q11EdgeS005G002082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (33884966311617558871181348660572113458398641644876222294557169118843286300829808401000756538343345534199642893327778101914575843780985340193682579326452261771634618821 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (33884966311617558871181348660572113458398641644876222294557169118843286300829808401000756538343345534199642893327778101914575843780985340193682579326452261771634618821 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G002082F04AtanShifted.lo) = q11EdgeS005G002082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G002082F04AtanValue_exact : atanI q11EdgeS005G002082F04AtanArgument = q11EdgeS005G002082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G002082F04AtanArgument q11EdgeS005G002082F04AtanMagnitude q11EdgeS005G002082F04AtanPositive q11EdgeS005G002082F04AtanValue
    q11EdgeS005G002082F04AtanMagnitude_exact q11EdgeS005G002082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F04AtanArgument = N3.frac (2945142299606910544229) (544481961637500000000) := by simp only [q11EdgeS005G002082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (544481961637500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 544481961637500000000 ≤ (2945142299606910544229 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G002082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G002082F04AtanPositive.lo = N3.frac (33884966311595354540741468775162650852772306982838924765346406460623521847526335919104460586255140855797234641685446021831701784321859275722245577308805986689965280827) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cfddd759d9dc175a
  have hBridge10 : q11EdgeS005G002082F04AtanPositive.hi = N3.frac (33884966311617558871181348660572113458398641644876222294557169118843286300829808401000756538343345534199642893327778101914575843780985340193682579326452261771634618821) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_70858345cf393a9f
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1526106556623 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (33884966311595354540741468775162650852772306982838924765346406460623521847526335919104460586255140855797234641685446021831701784321859275722245577308805986689965280827 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19423721357117915465614588449106425077058089913854350920850242792524398394676010837509228057503899080906105816895690990091723527915696157771742628457516167019733450752 rfl
  have hInt13 : (33884966311595354540741468775162650852772306982838924765346406460623521847526335919104460586255140855797234641685446021831701784321859275722245577308805986689965280827 : Int) * 1099511627776 < ((1526106556623 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4989327852775117531361808637010445798366493998705306282353008118295891531562937488587853264109815474804728230389684240520334469388738010912604763542483832980266549247 rfl
  have hBridge14 : (rdn q11EdgeS005G002082F04AtanPositive.lo) = N3.frac (1526106556623) 1099511627776 := root129_rdn_cert (1526106556623 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1526106556625 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (33884966311617558871181348660572113458398641644876222294557169118843286300829808401000756538343345534199642893327778101914575843780985340193682579326452261771634618821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19424591652853401381116773148603114470793344767843252635256952268707877551456116016953779015580672446950042490275161855788374815989681135347047427686837324190995972095 rfl
  have hInt17 : (33884966311617558871181348660572113458398641644876222294557169118843286300829808401000756538343345534199642893327778101914575843780985340193682579326452261771634618821 : Int) * 1099511627776 ≤ (1526106556625 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4988457557039631615859623937513756404631239144716404567946298642112412374782832309143302306033042108760791557010213374823683181314753033337299964313162675809004027904 rfl
  have hBridge18 : (rup q11EdgeS005G002082F04AtanPositive.hi) = N3.frac (1526106556625) 1099511627776 := root129_rup_cert (1526106556625 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G002082F04AtanValue.lo = N3.frac (1526106556623) (1099511627776) := by simp only [q11EdgeS005G002082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G002082F04AtanValue.hi = N3.frac (1526106556625) (1099511627776) := by simp only [q11EdgeS005G002082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1526106556623 : Int) * 1099511627776 = (1526106556623 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G002082F04AtanPositive.lo) = q11EdgeS005G002082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1526106556625 : Int) * 1099511627776 = (1526106556625 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G002082F04AtanPositive.hi) = q11EdgeS005G002082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G002082F04 : EV := ⟨⟨((434797706959 : Rat) / 68719476736), ((6956763311353 : Rat) / 1099511627776)⟩, ⟨((495711980469 : Rat) / 274877906944), ((1982847921877 : Rat) / 1099511627776)⟩, ⟨((1526106556623 : Rat) / 1099511627776), ((1526106556625 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G002082F04AtU_exact : edge q11EdgeS005G002082F04U q11EdgeS005G002082Y = q11EdgeS005G002082F04 := by
  refine q11Edge082_exact q11EdgeS005G002082F04U q11EdgeS005G002082Y q11EdgeS005G002082F04LogArgument q11EdgeS005G002082F04AtanArgument q11EdgeS005G002082F04LogValue q11EdgeS005G002082F04AtanValue q11EdgeS005G002082F04
    q11EdgeS005G002082F04LogArgument_exact q11EdgeS005G002082F04AtanArgument_exact q11EdgeS005G002082F04LogValue_exact q11EdgeS005G002082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G002082F04U = N3.frac (2945142299606910544229) (493403098902687605000) := by simp only [q11EdgeS005G002082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 493403098902687605000 ≤ (2945142299606910544229 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G002082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (98680619780537521 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 98680619780537521 ≤ (108896392327500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G002082F04LogValue.lo = N3.frac (495711980469) (137438953472) := by simp only [q11EdgeS005G002082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G002082F04LogValue.hi = N3.frac (1982847921877) (549755813888) := by simp only [q11EdgeS005G002082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (495711980469 : Int) * (274877906944 : Int) = (495711980469 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F04LogValue.lo) = N3.frac (495711980469) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1982847921877 : Int) * (1099511627776 : Int) = (1982847921877 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F04LogValue.hi) = N3.frac (1982847921877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G002082F04AtanValue.lo = N3.frac (1526106556623) (1099511627776) := by simp only [q11EdgeS005G002082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G002082F04AtanValue.hi = N3.frac (1526106556625) (1099511627776) := by simp only [q11EdgeS005G002082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((495711980469 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (220834073525 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F04LogValue.lo) - (1 : Rat)) = N3.frac (220834073525) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5425024444242167679947689164800 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2945142299606910544229 : Int) * (220834073525 : Int) * (5425024444242167679947689164800 : Int) = (26015510845319202468894590017489 : Int) * 493403098902687605000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F04LogValue.lo) - (1 : Rat))) = N3.frac (26015510845319202468894590017489) (5425024444242167679947689164800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (108896392327500000 : Int) * (1526106556623 : Int) * (3390640277651354799967305728 : Int) = (5193359322612134422188515625 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G002082Y * q11EdgeS005G002082F04AtanValue.lo) = N3.frac (5193359322612134422188515625) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5425024444242167679947689164800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (5425024444242167679947689164800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((26015510845319202468894590017489 : Int) * 3390640277651354799967305728 + (5193359322612134422188515625 : Int) * 5425024444242167679947689164800) * (5425024444242167679947689164800 : Int) = (34324885761498617544396215017489 : Int) * 5425024444242167679947689164800 * 3390640277651354799967305728 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F04AtanValue.lo)) = N3.frac (34324885761498617544396215017489) (5425024444242167679947689164800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1982847921877 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (883336294101 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F04LogValue.hi) - (1 : Rat)) = N3.frac (883336294101) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (493403098902687605000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2945142299606910544229 : Int) * (883336294101 : Int) * (542502444424216767994768916480000 : Int) = (2601551084534865389189065912293129 : Int) * 493403098902687605000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F04LogValue.hi) - (1 : Rat))) = N3.frac (2601551084534865389189065912293129) (542502444424216767994768916480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (98680619780537521 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (108896392327500000 : Int) * (1526106556625 : Int) * (3390640277651354799967305728 : Int) = (5193359322618940446708984375 : Int) * 98680619780537521 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G002082Y * q11EdgeS005G002082F04AtanValue.hi) = N3.frac (5193359322618940446708984375) (3390640277651354799967305728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3390640277651354799967305728 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (542502444424216767994768916480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((2601551084534865389189065912293129 : Int) * 3390640277651354799967305728 + (5193359322618940446708984375 : Int) * 542502444424216767994768916480000) * (542502444424216767994768916480000 : Int) = (3432488576153895860662503412293129 : Int) * 542502444424216767994768916480000 * 3390640277651354799967305728 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F04AtanValue.hi)) = N3.frac (3432488576153895860662503412293129) (542502444424216767994768916480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5425024444242167679947689164800 : Nat) := by decide +kernel
  have hInt79 : (6956763311344 : Int) * 5425024444242167679947689164800 ≤ (34324885761498617544396215017489 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (34324885761498617544396215017489 : Int) * 1099511627776 < ((6956763311344 : Int)+1) * 5425024444242167679947689164800 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F04AtanValue.lo))) = N3.frac (6956763311344) 1099511627776 := root129_rdn_cert (6956763311344 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (542502444424216767994768916480000 : Nat) := by decide +kernel
  have hInt83 : ((6956763311353 : Int)-1) * 542502444424216767994768916480000 < (3432488576153895860662503412293129 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3432488576153895860662503412293129 : Int) * 1099511627776 ≤ (6956763311353 : Int) * 542502444424216767994768916480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F04AtanValue.hi))) = N3.frac (6956763311353) 1099511627776 := root129_rup_cert (6956763311353 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G002082F04.g.lo = N3.frac (434797706959) (68719476736) := by simp only [q11EdgeS005G002082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (6956763311344 : Int) * 68719476736 = (434797706959 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F04AtanValue.lo))) = q11EdgeS005G002082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G002082F04.g.hi = N3.frac (6956763311353) (1099511627776) := by simp only [q11EdgeS005G002082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6956763311353 : Int) * 1099511627776 = (6956763311353 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G002082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G002082Y * q11EdgeS005G002082F04AtanValue.hi))) = q11EdgeS005G002082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G002082F04.l.lo = N3.frac (495711980469) (274877906944) := by simp only [q11EdgeS005G002082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (495711980469 : Int) * 274877906944 = (495711980469 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F04LogValue.lo) = q11EdgeS005G002082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G002082F04.l.hi = N3.frac (1982847921877) (1099511627776) := by simp only [q11EdgeS005G002082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1982847921877 : Int) * 1099511627776 = (1982847921877 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G002082F04LogValue.hi) = q11EdgeS005G002082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G002082F04.a.lo = N3.frac (1526106556623) (1099511627776) := by simp only [q11EdgeS005G002082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1526106556623 : Int) * 1099511627776 = (1526106556623 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G002082F04AtanValue.lo = q11EdgeS005G002082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G002082F04.a.hi = N3.frac (1526106556625) (1099511627776) := by simp only [q11EdgeS005G002082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1526106556625 : Int) * 1099511627776 = (1526106556625 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G002082F04AtanValue.hi = q11EdgeS005G002082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G002082F04_exact : edge (q11EdgeS005G002082X + frequencyEdge 4) q11EdgeS005G002082Y = q11EdgeS005G002082F04 := by
  rw [q11EdgeS005G002082F04U_exact]
  exact q11EdgeS005G002082F04AtU_exact

end Li2Lean.P0.Q11Data
end
