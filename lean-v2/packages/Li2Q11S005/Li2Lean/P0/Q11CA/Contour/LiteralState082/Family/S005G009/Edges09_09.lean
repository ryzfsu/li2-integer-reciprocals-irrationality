/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G009.Coordinates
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

def q11EdgeS005G009082F00U : Rat := ((258730661011825737861 : Rat) / 168657192715339445000)
def q11EdgeS005G009082F00LogArgument : Rat := ((104032169933437500410169922817957088855321 : Rat) / 28445248654619148752787401572908025000000)
def q11EdgeS005G009082F00AtanArgument : Rat := ((12320507667229797041 : Rat) / 9170916143750000000)
theorem q11EdgeS005G009082F00U_exact : q11EdgeS005G009082X + frequencyEdge 0 = q11EdgeS005G009082F00U := by
  have hBridge1 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((174402064654156015361 : Int) * 2 + (1 : Int) * 168657192715339445000) * (168657192715339445000 : Int) = (258730661011825737861 : Int) * 168657192715339445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082X + frequencyEdge 0) = N3.frac (258730661011825737861) (168657192715339445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G009082F00U = N3.frac (258730661011825737861) (168657192715339445000) := by simp only [q11EdgeS005G009082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (258730661011825737861 : Int) * 168657192715339445000 = (258730661011825737861 : Int) * 168657192715339445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G009082X + frequencyEdge 0) = q11EdgeS005G009082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G009082F00LogArgument_exact : q11EdgeS005G009082F00U ^ 2 + q11EdgeS005G009082Y ^ 2 = q11EdgeS005G009082F00LogArgument := by
  have hBridge1 : q11EdgeS005G009082F00U = N3.frac (258730661011825737861) (168657192715339445000) := by simp only [q11EdgeS005G009082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (258730661011825737861 : Int) * (258730661011825737861 : Int) * (28445248654619148752787401572908025000000 : Int) = (66941554947616282947318360317957088855321 : Int) * 168657192715339445000 * 168657192715339445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F00U * q11EdgeS005G009082F00U) = N3.frac (66941554947616282947318360317957088855321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F00U ^ 2) = (q11EdgeS005G009082F00U * q11EdgeS005G009082F00U) := pow_two q11EdgeS005G009082F00U
  have hBridge8 : (q11EdgeS005G009082F00U ^ 2) = N3.frac (66941554947616282947318360317957088855321) (28445248654619148752787401572908025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1137809946184765950111496062916321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38517847803750000 : Int) * (38517847803750000 : Int) * (1137809946184765950111496062916321 : Int) = (1483624599432848698514062500000000 : Int) * 33731438543067889 * 33731438543067889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G009082Y * q11EdgeS005G009082Y) = N3.frac (1483624599432848698514062500000000) (1137809946184765950111496062916321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G009082Y ^ 2) = (q11EdgeS005G009082Y * q11EdgeS005G009082Y) := pow_two q11EdgeS005G009082Y
  have hBridge16 : (q11EdgeS005G009082Y ^ 2) = N3.frac (1483624599432848698514062500000000) (1137809946184765950111496062916321) := hBridge15.trans hBridge14
  have hInt17 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1137809946184765950111496062916321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((66941554947616282947318360317957088855321 : Int) * 1137809946184765950111496062916321 + (1483624599432848698514062500000000 : Int) * 28445248654619148752787401572908025000000) * (28445248654619148752787401572908025000000 : Int) = (104032169933437500410169922817957088855321 : Int) * 28445248654619148752787401572908025000000 * 1137809946184765950111496062916321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G009082F00U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = N3.frac (104032169933437500410169922817957088855321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082F00LogArgument = N3.frac (104032169933437500410169922817957088855321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (104032169933437500410169922817957088855321 : Int) * 28445248654619148752787401572908025000000 = (104032169933437500410169922817957088855321 : Int) * 28445248654619148752787401572908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G009082F00U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = q11EdgeS005G009082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G009082F00AtanArgument_exact : q11EdgeS005G009082F00U / q11EdgeS005G009082Y = q11EdgeS005G009082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G009082F00U = N3.frac (258730661011825737861) (168657192715339445000) := by simp only [q11EdgeS005G009082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9170916143750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38517847803750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (258730661011825737861 : Int) * 33731438543067889 * (9170916143750000000 : Int) = (12320507667229797041 : Int) * 168657192715339445000 * (38517847803750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F00U / q11EdgeS005G009082Y) = N3.frac (12320507667229797041) (9170916143750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G009082F00AtanArgument = N3.frac (12320507667229797041) (9170916143750000000) := by simp only [q11EdgeS005G009082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9170916143750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9170916143750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12320507667229797041 : Int) * 9170916143750000000 = (12320507667229797041 : Int) * 9170916143750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082F00U / q11EdgeS005G009082Y) = q11EdgeS005G009082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G009082F00LogK : Int := 2
def q11EdgeS005G009082F00LogDown : Rat := ((502652402047 : Rat) / 549755813888)
def q11EdgeS005G009082F00LogUp : Rat := ((1005304804095 : Rat) / 1099511627776)
def q11EdgeS005G009082F00LogY : Rat := ((-47103411841 : Rat) / 1052408215935)
theorem q11EdgeS005G009082F00LogK_exact : logRed q11EdgeS005G009082F00LogArgument = q11EdgeS005G009082F00LogK := by
  have hBridge1 : q11EdgeS005G009082F00LogArgument = N3.frac (104032169933437500410169922817957088855321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28445248654619148752787401572908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-2314652854127162612889833463482788760919 : Int) * 104032169933437500410169922817957088855321 + (8465327970278456109488536007659149371266 : Int) * 28445248654619148752787401572908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G009082F00LogArgument.num = (104032169933437500410169922817957088855321 : Int) ∧ q11EdgeS005G009082F00LogArgument.den = (28445248654619148752787401572908025000000 : Nat) := N3.canonical hInt2 (-2314652854127162612889833463482788760919) (8465327970278456109488536007659149371266) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 104032169933437500410169922817957088855321 := by decide +kernel
  have hInt6 : (104032169933437500410169922817957088855321 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 104032169933437500410169922817957088855321 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28445248654619148752787401572908025000000 := by decide +kernel
  have hInt9 : (28445248654619148752787401572908025000000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28445248654619148752787401572908025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (113780994618476595011149606291632100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (104032169933437500410169922817957088855321 : Int) * 1 * (113780994618476595011149606291632100000000 : Int) = (104032169933437500410169922817957088855321 : Int) * 28445248654619148752787401572908025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082F00LogArgument / pow2z (2 : Int)) = N3.frac (104032169933437500410169922817957088855321) (113780994618476595011149606291632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (113780994618476595011149606291632100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (104032169933437500410169922817957088855321 : Int) * 3 ≤ (4 : Int) * 113780994618476595011149606291632100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G009082F00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (113780994618476595011149606291632100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 113780994618476595011149606291632100000000 ≤ (104032169933437500410169922817957088855321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G009082F00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G009082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G009082F00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 104032169933437500410169922817957088855321 : Int) - (Nat.log2 28445248654619148752787401572908025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G009082F00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G009082F00LogDown_exact : rdn (q11EdgeS005G009082F00LogArgument / pow2z q11EdgeS005G009082F00LogK) = q11EdgeS005G009082F00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G009082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G009082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F00LogArgument = N3.frac (104032169933437500410169922817957088855321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (113780994618476595011149606291632100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (104032169933437500410169922817957088855321 : Int) * 1 * (113780994618476595011149606291632100000000 : Int) = (104032169933437500410169922817957088855321 : Int) * 28445248654619148752787401572908025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F00LogArgument / pow2z q11EdgeS005G009082F00LogK) = N3.frac (104032169933437500410169922817957088855321) (113780994618476595011149606291632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (113780994618476595011149606291632100000000 : Nat) := by decide +kernel
  have hInt17 : (1005304804094 : Int) * 113780994618476595011149606291632100000000 ≤ (104032169933437500410169922817957088855321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (104032169933437500410169922817957088855321 : Int) * 1099511627776 < ((1005304804094 : Int)+1) * 113780994618476595011149606291632100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G009082F00LogArgument / pow2z q11EdgeS005G009082F00LogK)) = N3.frac (1005304804094) 1099511627776 := root129_rdn_cert (1005304804094 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082F00LogDown = N3.frac (502652402047) (549755813888) := by simp only [q11EdgeS005G009082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1005304804094 : Int) * 549755813888 = (502652402047 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G009082F00LogArgument / pow2z q11EdgeS005G009082F00LogK)) = q11EdgeS005G009082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082F00LogUp_exact : rup (q11EdgeS005G009082F00LogArgument / pow2z q11EdgeS005G009082F00LogK) = q11EdgeS005G009082F00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082F00LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G009082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G009082F00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F00LogArgument = N3.frac (104032169933437500410169922817957088855321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (113780994618476595011149606291632100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (104032169933437500410169922817957088855321 : Int) * 1 * (113780994618476595011149606291632100000000 : Int) = (104032169933437500410169922817957088855321 : Int) * 28445248654619148752787401572908025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F00LogArgument / pow2z q11EdgeS005G009082F00LogK) = N3.frac (104032169933437500410169922817957088855321) (113780994618476595011149606291632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (113780994618476595011149606291632100000000 : Nat) := by decide +kernel
  have hInt17 : ((1005304804095 : Int)-1) * 113780994618476595011149606291632100000000 < (104032169933437500410169922817957088855321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (104032169933437500410169922817957088855321 : Int) * 1099511627776 ≤ (1005304804095 : Int) * 113780994618476595011149606291632100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G009082F00LogArgument / pow2z q11EdgeS005G009082F00LogK)) = N3.frac (1005304804095) 1099511627776 := root129_rup_cert (1005304804095 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082F00LogUp = N3.frac (1005304804095) (1099511627776) := by simp only [q11EdgeS005G009082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1005304804095 : Int) * 1099511627776 = (1005304804095 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G009082F00LogArgument / pow2z q11EdgeS005G009082F00LogK)) = q11EdgeS005G009082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082F00LogY_exact : logCoordinate q11EdgeS005G009082F00LogDown = q11EdgeS005G009082F00LogY := by
  have hBridge1 : q11EdgeS005G009082F00LogDown = N3.frac (502652402047) (549755813888) := by simp only [q11EdgeS005G009082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((502652402047 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-47103411841 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082F00LogDown - (1 : Rat)) = N3.frac (-47103411841) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((502652402047 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1052408215935 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082F00LogDown + (1 : Rat)) = N3.frac (1052408215935) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-47103411841 : Int) * 549755813888 * (1052408215935 : Int) = (-47103411841 : Int) * 549755813888 * (1052408215935 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G009082F00LogDown - (1 : Rat)) / (q11EdgeS005G009082F00LogDown + (1 : Rat))) = N3.frac (-47103411841) (1052408215935) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G009082F00LogDown = ((q11EdgeS005G009082F00LogDown - (1 : Rat)) / (q11EdgeS005G009082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G009082F00LogDown = N3.frac (-47103411841) (1052408215935) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G009082F00LogY = N3.frac (-47103411841) (1052408215935) := by simp only [q11EdgeS005G009082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-47103411841 : Int) * 1052408215935 = (-47103411841 : Int) * 1052408215935 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G009082F00LogDown = q11EdgeS005G009082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G009082F00LogH0 : Rat := ((128417223804754468742362195525436191705885366485969755094991449202182296514329288382786683555703935465256031274336004952732 : Rat) / 128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125)
def q11EdgeS005G009082F00LogH1 : Rat := ((38669249633636722959483083821797109837356227915298698226182093315016403128661867456378404804346447 : Rat) / 115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125)
def q11EdgeS005G009082F00LogH2 : Rat := ((20953088861461393462631907285847238292067432522669688425200728404567359712 : Rat) / 104615516707124711542825180908613399102408524654055119547916359235204578125)
def q11EdgeS005G009082F00LogH3 : Rat := ((13514713831966607459069269880221582189332955913527 : Rat) / 94455585554997293280129635714261375664714322498125)
def q11EdgeS005G009082F00LogH4 : Rat := ((1355906907256216799805556 : Rat) / 12183193582642385467166475)
def q11EdgeS005G009082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082F00LogP1 : Rat := ((2218731407062859009281 : Rat) / 1107563052967489587924225)
def q11EdgeS005G009082F00LogP2 : Rat := ((4922769056687134165213269631781788844136961 : Rat) / 1226695916298666146495190074211186696944341850625)
def q11EdgeS005G009082F00LogP3 : Rat := ((10922302315788948331003924366798013382257430097754514493934135041 : Rat) / 1358643074118502747309417933878096092239071748753962591531381288768890625)
def q11EdgeS005G009082F00LogP4 : Rat := ((24233655185476336748136704128843145458240835088442703482974336168679787499744926315521 : Rat) / 1504782871063824140395416222419485623559739106262092797285321133250842680047820100841849812890625)
def q11EdgeS005G009082F00LogP5 : Rat := ((53767971867948062154615565008187867849160050080788242588421059786498909074481929249110808376446995673350401 : Rat) / 1666641910728633311568595095353990445378629593711294368648308738829734780227878813135545633671745727677636700740712890625)
def q11EdgeS005G009082F00LogP6 : Rat := ((119296687877488623589901538240119579211133681710059714243347472829191082995045749482963312078918270035988141857579906700824071681 : Rat) / 1845911002850175349777868522789610191421136925193259421436315863623330969382592823749660477777423180525534407339715025694905875878442793212890625)
theorem q11EdgeS005G009082F00LogH6_exact : hsum (q11EdgeS005G009082F00LogY ^ 2) 6 0 = q11EdgeS005G009082F00LogH6 := by
  have hBridge1 : q11EdgeS005G009082F00LogY = N3.frac (-47103411841) (1052408215935) := by simp only [q11EdgeS005G009082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-47103411841 : Int) * (-47103411841 : Int) * (1107563052967489587924225 : Int) = (2218731407062859009281 : Int) * 1052408215935 * 1052408215935 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) = N3.frac (2218731407062859009281) (1107563052967489587924225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F00LogY ^ 2) = (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) := pow_two q11EdgeS005G009082F00LogY
  have hBridge8 : (q11EdgeS005G009082F00LogY ^ 2) = N3.frac (2218731407062859009281) (1107563052967489587924225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G009082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G009082F00LogH5_exact : hsum (q11EdgeS005G009082F00LogY ^ 2) 5 1 = q11EdgeS005G009082F00LogH5 := by
  have hBridge1 : q11EdgeS005G009082F00LogY = N3.frac (-47103411841) (1052408215935) := by simp only [q11EdgeS005G009082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-47103411841 : Int) * (-47103411841 : Int) * (1107563052967489587924225 : Int) = (2218731407062859009281 : Int) * 1052408215935 * 1052408215935 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) = N3.frac (2218731407062859009281) (1107563052967489587924225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F00LogY ^ 2) = (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) := pow_two q11EdgeS005G009082F00LogY
  have hBridge8 : (q11EdgeS005G009082F00LogY ^ 2) = N3.frac (2218731407062859009281) (1107563052967489587924225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2218731407062859009281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1107563052967489587924225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH6)) = q11EdgeS005G009082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F00LogY ^ 2) 5 0 q11EdgeS005G009082F00LogH6 q11EdgeS005G009082F00LogH5 q11EdgeS005G009082F00LogH6_exact hBridge32
theorem q11EdgeS005G009082F00LogH4_exact : hsum (q11EdgeS005G009082F00LogY ^ 2) 4 2 = q11EdgeS005G009082F00LogH4 := by
  have hBridge1 : q11EdgeS005G009082F00LogY = N3.frac (-47103411841) (1052408215935) := by simp only [q11EdgeS005G009082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-47103411841 : Int) * (-47103411841 : Int) * (1107563052967489587924225 : Int) = (2218731407062859009281 : Int) * 1052408215935 * 1052408215935 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) = N3.frac (2218731407062859009281) (1107563052967489587924225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F00LogY ^ 2) = (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) := pow_two q11EdgeS005G009082F00LogY
  have hBridge8 : (q11EdgeS005G009082F00LogY ^ 2) = N3.frac (2218731407062859009281) (1107563052967489587924225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F00LogH4 = N3.frac (1355906907256216799805556) (12183193582642385467166475) := by simp only [q11EdgeS005G009082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12183193582642385467166475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2218731407062859009281 : Int) * (1 : Int) * (12183193582642385467166475 : Int) = (2218731407062859009281 : Int) * 1107563052967489587924225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH5) = N3.frac (2218731407062859009281) (12183193582642385467166475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12183193582642385467166475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12183193582642385467166475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12183193582642385467166475 + (2218731407062859009281 : Int) * 9) * (12183193582642385467166475 : Int) = (1355906907256216799805556 : Int) * 9 * 12183193582642385467166475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH5)) = N3.frac (1355906907256216799805556) (12183193582642385467166475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12183193582642385467166475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12183193582642385467166475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1355906907256216799805556 : Int) * 12183193582642385467166475 = (1355906907256216799805556 : Int) * 12183193582642385467166475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH5)) = q11EdgeS005G009082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F00LogY ^ 2) 4 1 q11EdgeS005G009082F00LogH5 q11EdgeS005G009082F00LogH4 q11EdgeS005G009082F00LogH5_exact hBridge32
theorem q11EdgeS005G009082F00LogH3_exact : hsum (q11EdgeS005G009082F00LogY ^ 2) 3 3 = q11EdgeS005G009082F00LogH3 := by
  have hBridge1 : q11EdgeS005G009082F00LogY = N3.frac (-47103411841) (1052408215935) := by simp only [q11EdgeS005G009082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-47103411841 : Int) * (-47103411841 : Int) * (1107563052967489587924225 : Int) = (2218731407062859009281 : Int) * 1052408215935 * 1052408215935 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) = N3.frac (2218731407062859009281) (1107563052967489587924225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F00LogY ^ 2) = (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) := pow_two q11EdgeS005G009082F00LogY
  have hBridge8 : (q11EdgeS005G009082F00LogY ^ 2) = N3.frac (2218731407062859009281) (1107563052967489587924225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F00LogH3 = N3.frac (13514713831966607459069269880221582189332955913527) (94455585554997293280129635714261375664714322498125) := by simp only [q11EdgeS005G009082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F00LogH4 = N3.frac (1355906907256216799805556) (12183193582642385467166475) := by simp only [q11EdgeS005G009082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12183193582642385467166475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (13493655079285327611447090816323053666387760356875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2218731407062859009281 : Int) * (1355906907256216799805556 : Int) * (13493655079285327611447090816323053666387760356875 : Int) = (3008393240182835374597009128361217563599365236 : Int) * 1107563052967489587924225 * 12183193582642385467166475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH4) = N3.frac (3008393240182835374597009128361217563599365236) (13493655079285327611447090816323053666387760356875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (13493655079285327611447090816323053666387760356875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (94455585554997293280129635714261375664714322498125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 13493655079285327611447090816323053666387760356875 + (3008393240182835374597009128361217563599365236 : Int) * 7) * (94455585554997293280129635714261375664714322498125 : Int) = (13514713831966607459069269880221582189332955913527 : Int) * 7 * 13493655079285327611447090816323053666387760356875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH4)) = N3.frac (13514713831966607459069269880221582189332955913527) (94455585554997293280129635714261375664714322498125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94455585554997293280129635714261375664714322498125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (94455585554997293280129635714261375664714322498125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13514713831966607459069269880221582189332955913527 : Int) * 94455585554997293280129635714261375664714322498125 = (13514713831966607459069269880221582189332955913527 : Int) * 94455585554997293280129635714261375664714322498125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH4)) = q11EdgeS005G009082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F00LogY ^ 2) 3 2 q11EdgeS005G009082F00LogH4 q11EdgeS005G009082F00LogH3 q11EdgeS005G009082F00LogH4_exact hBridge32
theorem q11EdgeS005G009082F00LogH2_exact : hsum (q11EdgeS005G009082F00LogY ^ 2) 2 4 = q11EdgeS005G009082F00LogH2 := by
  have hBridge1 : q11EdgeS005G009082F00LogY = N3.frac (-47103411841) (1052408215935) := by simp only [q11EdgeS005G009082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-47103411841 : Int) * (-47103411841 : Int) * (1107563052967489587924225 : Int) = (2218731407062859009281 : Int) * 1052408215935 * 1052408215935 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) = N3.frac (2218731407062859009281) (1107563052967489587924225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F00LogY ^ 2) = (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) := pow_two q11EdgeS005G009082F00LogY
  have hBridge8 : (q11EdgeS005G009082F00LogY ^ 2) = N3.frac (2218731407062859009281) (1107563052967489587924225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F00LogH2 = N3.frac (20953088861461393462631907285847238292067432522669688425200728404567359712) (104615516707124711542825180908613399102408524654055119547916359235204578125) := by simp only [q11EdgeS005G009082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F00LogH3 = N3.frac (13514713831966607459069269880221582189332955913527) (94455585554997293280129635714261375664714322498125) := by simp only [q11EdgeS005G009082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (94455585554997293280129635714261375664714322498125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (104615516707124711542825180908613399102408524654055119547916359235204578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2218731407062859009281 : Int) * (13514713831966607459069269880221582189332955913527 : Int) * (104615516707124711542825180908613399102408524654055119547916359235204578125 : Int) = (29985520036451154066871104124558471585727591858664515617456557526444087 : Int) * 1107563052967489587924225 * 94455585554997293280129635714261375664714322498125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH3) = N3.frac (29985520036451154066871104124558471585727591858664515617456557526444087) (104615516707124711542825180908613399102408524654055119547916359235204578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (104615516707124711542825180908613399102408524654055119547916359235204578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (104615516707124711542825180908613399102408524654055119547916359235204578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 104615516707124711542825180908613399102408524654055119547916359235204578125 + (29985520036451154066871104124558471585727591858664515617456557526444087 : Int) * 5) * (104615516707124711542825180908613399102408524654055119547916359235204578125 : Int) = (20953088861461393462631907285847238292067432522669688425200728404567359712 : Int) * 5 * 104615516707124711542825180908613399102408524654055119547916359235204578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH3)) = N3.frac (20953088861461393462631907285847238292067432522669688425200728404567359712) (104615516707124711542825180908613399102408524654055119547916359235204578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104615516707124711542825180908613399102408524654055119547916359235204578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (104615516707124711542825180908613399102408524654055119547916359235204578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20953088861461393462631907285847238292067432522669688425200728404567359712 : Int) * 104615516707124711542825180908613399102408524654055119547916359235204578125 = (20953088861461393462631907285847238292067432522669688425200728404567359712 : Int) * 104615516707124711542825180908613399102408524654055119547916359235204578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH3)) = q11EdgeS005G009082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F00LogY ^ 2) 2 3 q11EdgeS005G009082F00LogH3 q11EdgeS005G009082F00LogH2 q11EdgeS005G009082F00LogH3_exact hBridge32
theorem q11EdgeS005G009082F00LogH1_exact : hsum (q11EdgeS005G009082F00LogY ^ 2) 1 5 = q11EdgeS005G009082F00LogH1 := by
  have hBridge1 : q11EdgeS005G009082F00LogY = N3.frac (-47103411841) (1052408215935) := by simp only [q11EdgeS005G009082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-47103411841 : Int) * (-47103411841 : Int) * (1107563052967489587924225 : Int) = (2218731407062859009281 : Int) * 1052408215935 * 1052408215935 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) = N3.frac (2218731407062859009281) (1107563052967489587924225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F00LogY ^ 2) = (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) := pow_two q11EdgeS005G009082F00LogY
  have hBridge8 : (q11EdgeS005G009082F00LogY ^ 2) = N3.frac (2218731407062859009281) (1107563052967489587924225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F00LogH1 = N3.frac (38669249633636722959483083821797109837356227915298698226182093315016403128661867456378404804346447) (115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125) := by simp only [q11EdgeS005G009082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F00LogH2 = N3.frac (20953088861461393462631907285847238292067432522669688425200728404567359712) (104615516707124711542825180908613399102408524654055119547916359235204578125) := by simp only [q11EdgeS005G009082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (104615516707124711542825180908613399102408524654055119547916359235204578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2218731407062859009281 : Int) * (20953088861461393462631907285847238292067432522669688425200728404567359712 : Int) * (115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125 : Int) = (46489276331903356000734113030312165989590854571649762525517561578107674101151534770926273487072 : Int) * 1107563052967489587924225 * 104615516707124711542825180908613399102408524654055119547916359235204578125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH2) = N3.frac (46489276331903356000734113030312165989590854571649762525517561578107674101151534770926273487072) (115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125 + (46489276331903356000734113030312165989590854571649762525517561578107674101151534770926273487072 : Int) * 3) * (115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125 : Int) = (38669249633636722959483083821797109837356227915298698226182093315016403128661867456378404804346447 : Int) * 3 * 115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH2)) = N3.frac (38669249633636722959483083821797109837356227915298698226182093315016403128661867456378404804346447) (115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38669249633636722959483083821797109837356227915298698226182093315016403128661867456378404804346447 : Int) * 115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125 = (38669249633636722959483083821797109837356227915298698226182093315016403128661867456378404804346447 : Int) * 115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH2)) = q11EdgeS005G009082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F00LogY ^ 2) 1 4 q11EdgeS005G009082F00LogH2 q11EdgeS005G009082F00LogH1 q11EdgeS005G009082F00LogH2_exact hBridge32
theorem q11EdgeS005G009082F00LogH0_exact : hsum (q11EdgeS005G009082F00LogY ^ 2) 0 6 = q11EdgeS005G009082F00LogH0 := by
  have hBridge1 : q11EdgeS005G009082F00LogY = N3.frac (-47103411841) (1052408215935) := by simp only [q11EdgeS005G009082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-47103411841 : Int) * (-47103411841 : Int) * (1107563052967489587924225 : Int) = (2218731407062859009281 : Int) * 1052408215935 * 1052408215935 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) = N3.frac (2218731407062859009281) (1107563052967489587924225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F00LogY ^ 2) = (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) := pow_two q11EdgeS005G009082F00LogY
  have hBridge8 : (q11EdgeS005G009082F00LogY ^ 2) = N3.frac (2218731407062859009281) (1107563052967489587924225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082F00LogH0 = N3.frac (128417223804754468742362195525436191705885366485969755094991449202182296514329288382786683555703935465256031274336004952732) (128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125) := by simp only [q11EdgeS005G009082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082F00LogH1 = N3.frac (38669249633636722959483083821797109837356227915298698226182093315016403128661867456378404804346447) (115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125) := by simp only [q11EdgeS005G009082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2218731407062859009281 : Int) * (38669249633636722959483083821797109837356227915298698226182093315016403128661867456378404804346447 : Int) * (128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125 : Int) = (85796678649703751580373183178927411730887770200088709071676312292718436782619771349669762979514434078005317301112374607 : Int) * 1107563052967489587924225 * 115868281071914458810447049126300393014099911182181145390969727260314886363682147764822435592578125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH1) = N3.frac (85796678649703751580373183178927411730887770200088709071676312292718436782619771349669762979514434078005317301112374607) (128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125 + (85796678649703751580373183178927411730887770200088709071676312292718436782619771349669762979514434078005317301112374607 : Int) * 1) * (128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125 : Int) = (128417223804754468742362195525436191705885366485969755094991449202182296514329288382786683555703935465256031274336004952732 : Int) * 1 * 128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH1)) = N3.frac (128417223804754468742362195525436191705885366485969755094991449202182296514329288382786683555703935465256031274336004952732) (128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (128417223804754468742362195525436191705885366485969755094991449202182296514329288382786683555703935465256031274336004952732 : Int) * 128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125 = (128417223804754468742362195525436191705885366485969755094991449202182296514329288382786683555703935465256031274336004952732 : Int) * 128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082F00LogY ^ 2) * q11EdgeS005G009082F00LogH1)) = q11EdgeS005G009082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082F00LogY ^ 2) 0 5 q11EdgeS005G009082F00LogH1 q11EdgeS005G009082F00LogH0 q11EdgeS005G009082F00LogH1_exact hBridge32
theorem q11EdgeS005G009082F00LogP0_exact : (q11EdgeS005G009082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G009082F00LogP0 := by
  have hBridge1 : q11EdgeS005G009082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G009082F00LogP1_exact : (q11EdgeS005G009082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G009082F00LogP1 := by
  have hBridge1 : q11EdgeS005G009082F00LogP1 = N3.frac (2218731407062859009281) (1107563052967489587924225) := by simp only [q11EdgeS005G009082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F00LogY = N3.frac (-47103411841) (1052408215935) := by simp only [q11EdgeS005G009082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-47103411841 : Int) * (-47103411841 : Int) * (1107563052967489587924225 : Int) = (2218731407062859009281 : Int) * 1052408215935 * 1052408215935 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) = N3.frac (2218731407062859009281) (1107563052967489587924225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F00LogY ^ 2) = (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) := pow_two q11EdgeS005G009082F00LogY
  have hBridge10 : (q11EdgeS005G009082F00LogY ^ 2) = N3.frac (2218731407062859009281) (1107563052967489587924225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2218731407062859009281 : Int) * (1107563052967489587924225 : Int) = (2218731407062859009281 : Int) * 1 * 1107563052967489587924225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F00LogP0 * (q11EdgeS005G009082F00LogY ^ 2)) = N3.frac (2218731407062859009281) (1107563052967489587924225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2218731407062859009281 : Int) * 1107563052967489587924225 = (2218731407062859009281 : Int) * 1107563052967489587924225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F00LogP0 * (q11EdgeS005G009082F00LogY ^ 2)) = q11EdgeS005G009082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F00LogY ^ 2) 0 q11EdgeS005G009082F00LogP0 q11EdgeS005G009082F00LogP1 q11EdgeS005G009082F00LogP0_exact hBridge19
theorem q11EdgeS005G009082F00LogP2_exact : (q11EdgeS005G009082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G009082F00LogP2 := by
  have hBridge1 : q11EdgeS005G009082F00LogP2 = N3.frac (4922769056687134165213269631781788844136961) (1226695916298666146495190074211186696944341850625) := by simp only [q11EdgeS005G009082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F00LogP1 = N3.frac (2218731407062859009281) (1107563052967489587924225) := by simp only [q11EdgeS005G009082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F00LogY = N3.frac (-47103411841) (1052408215935) := by simp only [q11EdgeS005G009082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-47103411841 : Int) * (-47103411841 : Int) * (1107563052967489587924225 : Int) = (2218731407062859009281 : Int) * 1052408215935 * 1052408215935 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) = N3.frac (2218731407062859009281) (1107563052967489587924225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F00LogY ^ 2) = (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) := pow_two q11EdgeS005G009082F00LogY
  have hBridge10 : (q11EdgeS005G009082F00LogY ^ 2) = N3.frac (2218731407062859009281) (1107563052967489587924225) := hBridge9.trans hBridge8
  have hInt11 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1226695916298666146495190074211186696944341850625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2218731407062859009281 : Int) * (2218731407062859009281 : Int) * (1226695916298666146495190074211186696944341850625 : Int) = (4922769056687134165213269631781788844136961 : Int) * 1107563052967489587924225 * 1107563052967489587924225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F00LogP1 * (q11EdgeS005G009082F00LogY ^ 2)) = N3.frac (4922769056687134165213269631781788844136961) (1226695916298666146495190074211186696944341850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1226695916298666146495190074211186696944341850625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1226695916298666146495190074211186696944341850625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4922769056687134165213269631781788844136961 : Int) * 1226695916298666146495190074211186696944341850625 = (4922769056687134165213269631781788844136961 : Int) * 1226695916298666146495190074211186696944341850625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F00LogP1 * (q11EdgeS005G009082F00LogY ^ 2)) = q11EdgeS005G009082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F00LogY ^ 2) 1 q11EdgeS005G009082F00LogP1 q11EdgeS005G009082F00LogP2 q11EdgeS005G009082F00LogP1_exact hBridge19
theorem q11EdgeS005G009082F00LogP3_exact : (q11EdgeS005G009082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G009082F00LogP3 := by
  have hBridge1 : q11EdgeS005G009082F00LogP3 = N3.frac (10922302315788948331003924366798013382257430097754514493934135041) (1358643074118502747309417933878096092239071748753962591531381288768890625) := by simp only [q11EdgeS005G009082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F00LogP2 = N3.frac (4922769056687134165213269631781788844136961) (1226695916298666146495190074211186696944341850625) := by simp only [q11EdgeS005G009082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F00LogY = N3.frac (-47103411841) (1052408215935) := by simp only [q11EdgeS005G009082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-47103411841 : Int) * (-47103411841 : Int) * (1107563052967489587924225 : Int) = (2218731407062859009281 : Int) * 1052408215935 * 1052408215935 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) = N3.frac (2218731407062859009281) (1107563052967489587924225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F00LogY ^ 2) = (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) := pow_two q11EdgeS005G009082F00LogY
  have hBridge10 : (q11EdgeS005G009082F00LogY ^ 2) = N3.frac (2218731407062859009281) (1107563052967489587924225) := hBridge9.trans hBridge8
  have hInt11 : (1226695916298666146495190074211186696944341850625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1358643074118502747309417933878096092239071748753962591531381288768890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4922769056687134165213269631781788844136961 : Int) * (2218731407062859009281 : Int) * (1358643074118502747309417933878096092239071748753962591531381288768890625 : Int) = (10922302315788948331003924366798013382257430097754514493934135041 : Int) * 1226695916298666146495190074211186696944341850625 * 1107563052967489587924225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F00LogP2 * (q11EdgeS005G009082F00LogY ^ 2)) = N3.frac (10922302315788948331003924366798013382257430097754514493934135041) (1358643074118502747309417933878096092239071748753962591531381288768890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1358643074118502747309417933878096092239071748753962591531381288768890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1358643074118502747309417933878096092239071748753962591531381288768890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10922302315788948331003924366798013382257430097754514493934135041 : Int) * 1358643074118502747309417933878096092239071748753962591531381288768890625 = (10922302315788948331003924366798013382257430097754514493934135041 : Int) * 1358643074118502747309417933878096092239071748753962591531381288768890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F00LogP2 * (q11EdgeS005G009082F00LogY ^ 2)) = q11EdgeS005G009082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F00LogY ^ 2) 2 q11EdgeS005G009082F00LogP2 q11EdgeS005G009082F00LogP3 q11EdgeS005G009082F00LogP2_exact hBridge19
theorem q11EdgeS005G009082F00LogP4_exact : (q11EdgeS005G009082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G009082F00LogP4 := by
  have hBridge1 : q11EdgeS005G009082F00LogP4 = N3.frac (24233655185476336748136704128843145458240835088442703482974336168679787499744926315521) (1504782871063824140395416222419485623559739106262092797285321133250842680047820100841849812890625) := by simp only [q11EdgeS005G009082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F00LogP3 = N3.frac (10922302315788948331003924366798013382257430097754514493934135041) (1358643074118502747309417933878096092239071748753962591531381288768890625) := by simp only [q11EdgeS005G009082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F00LogY = N3.frac (-47103411841) (1052408215935) := by simp only [q11EdgeS005G009082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-47103411841 : Int) * (-47103411841 : Int) * (1107563052967489587924225 : Int) = (2218731407062859009281 : Int) * 1052408215935 * 1052408215935 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) = N3.frac (2218731407062859009281) (1107563052967489587924225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F00LogY ^ 2) = (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) := pow_two q11EdgeS005G009082F00LogY
  have hBridge10 : (q11EdgeS005G009082F00LogY ^ 2) = N3.frac (2218731407062859009281) (1107563052967489587924225) := hBridge9.trans hBridge8
  have hInt11 : (1358643074118502747309417933878096092239071748753962591531381288768890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1504782871063824140395416222419485623559739106262092797285321133250842680047820100841849812890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10922302315788948331003924366798013382257430097754514493934135041 : Int) * (2218731407062859009281 : Int) * (1504782871063824140395416222419485623559739106262092797285321133250842680047820100841849812890625 : Int) = (24233655185476336748136704128843145458240835088442703482974336168679787499744926315521 : Int) * 1358643074118502747309417933878096092239071748753962591531381288768890625 * 1107563052967489587924225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F00LogP3 * (q11EdgeS005G009082F00LogY ^ 2)) = N3.frac (24233655185476336748136704128843145458240835088442703482974336168679787499744926315521) (1504782871063824140395416222419485623559739106262092797285321133250842680047820100841849812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1504782871063824140395416222419485623559739106262092797285321133250842680047820100841849812890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1504782871063824140395416222419485623559739106262092797285321133250842680047820100841849812890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24233655185476336748136704128843145458240835088442703482974336168679787499744926315521 : Int) * 1504782871063824140395416222419485623559739106262092797285321133250842680047820100841849812890625 = (24233655185476336748136704128843145458240835088442703482974336168679787499744926315521 : Int) * 1504782871063824140395416222419485623559739106262092797285321133250842680047820100841849812890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F00LogP3 * (q11EdgeS005G009082F00LogY ^ 2)) = q11EdgeS005G009082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F00LogY ^ 2) 3 q11EdgeS005G009082F00LogP3 q11EdgeS005G009082F00LogP4 q11EdgeS005G009082F00LogP3_exact hBridge19
theorem q11EdgeS005G009082F00LogP5_exact : (q11EdgeS005G009082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G009082F00LogP5 := by
  have hBridge1 : q11EdgeS005G009082F00LogP5 = N3.frac (53767971867948062154615565008187867849160050080788242588421059786498909074481929249110808376446995673350401) (1666641910728633311568595095353990445378629593711294368648308738829734780227878813135545633671745727677636700740712890625) := by simp only [q11EdgeS005G009082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F00LogP4 = N3.frac (24233655185476336748136704128843145458240835088442703482974336168679787499744926315521) (1504782871063824140395416222419485623559739106262092797285321133250842680047820100841849812890625) := by simp only [q11EdgeS005G009082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F00LogY = N3.frac (-47103411841) (1052408215935) := by simp only [q11EdgeS005G009082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-47103411841 : Int) * (-47103411841 : Int) * (1107563052967489587924225 : Int) = (2218731407062859009281 : Int) * 1052408215935 * 1052408215935 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) = N3.frac (2218731407062859009281) (1107563052967489587924225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F00LogY ^ 2) = (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) := pow_two q11EdgeS005G009082F00LogY
  have hBridge10 : (q11EdgeS005G009082F00LogY ^ 2) = N3.frac (2218731407062859009281) (1107563052967489587924225) := hBridge9.trans hBridge8
  have hInt11 : (1504782871063824140395416222419485623559739106262092797285321133250842680047820100841849812890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1666641910728633311568595095353990445378629593711294368648308738829734780227878813135545633671745727677636700740712890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24233655185476336748136704128843145458240835088442703482974336168679787499744926315521 : Int) * (2218731407062859009281 : Int) * (1666641910728633311568595095353990445378629593711294368648308738829734780227878813135545633671745727677636700740712890625 : Int) = (53767971867948062154615565008187867849160050080788242588421059786498909074481929249110808376446995673350401 : Int) * 1504782871063824140395416222419485623559739106262092797285321133250842680047820100841849812890625 * 1107563052967489587924225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F00LogP4 * (q11EdgeS005G009082F00LogY ^ 2)) = N3.frac (53767971867948062154615565008187867849160050080788242588421059786498909074481929249110808376446995673350401) (1666641910728633311568595095353990445378629593711294368648308738829734780227878813135545633671745727677636700740712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1666641910728633311568595095353990445378629593711294368648308738829734780227878813135545633671745727677636700740712890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1666641910728633311568595095353990445378629593711294368648308738829734780227878813135545633671745727677636700740712890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (53767971867948062154615565008187867849160050080788242588421059786498909074481929249110808376446995673350401 : Int) * 1666641910728633311568595095353990445378629593711294368648308738829734780227878813135545633671745727677636700740712890625 = (53767971867948062154615565008187867849160050080788242588421059786498909074481929249110808376446995673350401 : Int) * 1666641910728633311568595095353990445378629593711294368648308738829734780227878813135545633671745727677636700740712890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F00LogP4 * (q11EdgeS005G009082F00LogY ^ 2)) = q11EdgeS005G009082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F00LogY ^ 2) 4 q11EdgeS005G009082F00LogP4 q11EdgeS005G009082F00LogP5 q11EdgeS005G009082F00LogP4_exact hBridge19
theorem q11EdgeS005G009082F00LogP6_exact : (q11EdgeS005G009082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G009082F00LogP6 := by
  have hBridge1 : q11EdgeS005G009082F00LogP6 = N3.frac (119296687877488623589901538240119579211133681710059714243347472829191082995045749482963312078918270035988141857579906700824071681) (1845911002850175349777868522789610191421136925193259421436315863623330969382592823749660477777423180525534407339715025694905875878442793212890625) := by simp only [q11EdgeS005G009082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082F00LogP5 = N3.frac (53767971867948062154615565008187867849160050080788242588421059786498909074481929249110808376446995673350401) (1666641910728633311568595095353990445378629593711294368648308738829734780227878813135545633671745727677636700740712890625) := by simp only [q11EdgeS005G009082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F00LogY = N3.frac (-47103411841) (1052408215935) := by simp only [q11EdgeS005G009082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-47103411841 : Int) * (-47103411841 : Int) * (1107563052967489587924225 : Int) = (2218731407062859009281 : Int) * 1052408215935 * 1052408215935 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) = N3.frac (2218731407062859009281) (1107563052967489587924225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F00LogY ^ 2) = (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) := pow_two q11EdgeS005G009082F00LogY
  have hBridge10 : (q11EdgeS005G009082F00LogY ^ 2) = N3.frac (2218731407062859009281) (1107563052967489587924225) := hBridge9.trans hBridge8
  have hInt11 : (1666641910728633311568595095353990445378629593711294368648308738829734780227878813135545633671745727677636700740712890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1845911002850175349777868522789610191421136925193259421436315863623330969382592823749660477777423180525534407339715025694905875878442793212890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (53767971867948062154615565008187867849160050080788242588421059786498909074481929249110808376446995673350401 : Int) * (2218731407062859009281 : Int) * (1845911002850175349777868522789610191421136925193259421436315863623330969382592823749660477777423180525534407339715025694905875878442793212890625 : Int) = (119296687877488623589901538240119579211133681710059714243347472829191082995045749482963312078918270035988141857579906700824071681 : Int) * 1666641910728633311568595095353990445378629593711294368648308738829734780227878813135545633671745727677636700740712890625 * 1107563052967489587924225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082F00LogP5 * (q11EdgeS005G009082F00LogY ^ 2)) = N3.frac (119296687877488623589901538240119579211133681710059714243347472829191082995045749482963312078918270035988141857579906700824071681) (1845911002850175349777868522789610191421136925193259421436315863623330969382592823749660477777423180525534407339715025694905875878442793212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1845911002850175349777868522789610191421136925193259421436315863623330969382592823749660477777423180525534407339715025694905875878442793212890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1845911002850175349777868522789610191421136925193259421436315863623330969382592823749660477777423180525534407339715025694905875878442793212890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (119296687877488623589901538240119579211133681710059714243347472829191082995045749482963312078918270035988141857579906700824071681 : Int) * 1845911002850175349777868522789610191421136925193259421436315863623330969382592823749660477777423180525534407339715025694905875878442793212890625 = (119296687877488623589901538240119579211133681710059714243347472829191082995045749482963312078918270035988141857579906700824071681 : Int) * 1845911002850175349777868522789610191421136925193259421436315863623330969382592823749660477777423180525534407339715025694905875878442793212890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082F00LogP5 * (q11EdgeS005G009082F00LogY ^ 2)) = q11EdgeS005G009082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F00LogY ^ 2) 5 q11EdgeS005G009082F00LogP5 q11EdgeS005G009082F00LogP6 q11EdgeS005G009082F00LogP5_exact hBridge19
def q11EdgeS005G009082F00LogPositive : QI := ⟨((712878830029 : Rat) / 549755813888), ((356439415015 : Rat) / 274877906944)⟩
theorem q11EdgeS005G009082F00LogPositive_exact : logPos q11EdgeS005G009082F00LogArgument q11EdgeS005G009082F00LogK = q11EdgeS005G009082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G009082F00LogArgument q11EdgeS005G009082F00LogK q11EdgeS005G009082F00LogDown q11EdgeS005G009082F00LogUp q11EdgeS005G009082F00LogY q11EdgeS005G009082F00LogH0 q11EdgeS005G009082F00LogP6 q11EdgeS005G009082F00LogPositive
    q11EdgeS005G009082F00LogDown_exact q11EdgeS005G009082F00LogUp_exact q11EdgeS005G009082F00LogY_exact q11EdgeS005G009082F00LogH0_exact q11EdgeS005G009082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F00LogDown = N3.frac (502652402047) (549755813888) := by simp only [q11EdgeS005G009082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082F00LogUp = N3.frac (1005304804095) (1099511627776) := by simp only [q11EdgeS005G009082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082F00LogY = N3.frac (-47103411841) (1052408215935) := by simp only [q11EdgeS005G009082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G009082F00LogH0 = N3.frac (128417223804754468742362195525436191705885366485969755094991449202182296514329288382786683555703935465256031274336004952732) (128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125) := by simp only [q11EdgeS005G009082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082F00LogP6 = N3.frac (119296687877488623589901538240119579211133681710059714243347472829191082995045749482963312078918270035988141857579906700824071681) (1845911002850175349777868522789610191421136925193259421436315863623330969382592823749660477777423180525534407339715025694905875878442793212890625) := by simp only [q11EdgeS005G009082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (502652402047 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G009082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1052408215935 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-47103411841 : Int) * 1 < (0 : Int) * 1052408215935 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G009082F00LogY) = N3.frac (47103411841) (1052408215935) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-47103411841) (1052408215935))
  have hInt18 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (135057048270176379989851144372043090476604891994553084551595967391089070063740776595065091422225095820527859308818212260688903857421875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-47103411841 : Int) * (128417223804754468742362195525436191705885366485969755094991449202182296514329288382786683555703935465256031274336004952732 : Int) * (135057048270176379989851144372043090476604891994553084551595967391089070063740776595065091422225095820527859308818212260688903857421875 : Int) = (-6048889380353218715056647819023588329088946761123852322509290308143823588673631228582858010774864736884440787624224895103151134099612 : Int) * 1052408215935 * 128331427126104764990781822342257264294154478715769666385919772889889578077546668611437013792724421031178025957034892578125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogH0) = N3.frac (-6048889380353218715056647819023588329088946761123852322509290308143823588673631228582858010774864736884440787624224895103151134099612) (135057048270176379989851144372043090476604891994553084551595967391089070063740776595065091422225095820527859308818212260688903857421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (135057048270176379989851144372043090476604891994553084551595967391089070063740776595065091422225095820527859308818212260688903857421875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (135057048270176379989851144372043090476604891994553084551595967391089070063740776595065091422225095820527859308818212260688903857421875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-6048889380353218715056647819023588329088946761123852322509290308143823588673631228582858010774864736884440787624224895103151134099612 : Int) * (135057048270176379989851144372043090476604891994553084551595967391089070063740776595065091422225095820527859308818212260688903857421875 : Int) = (-12097778760706437430113295638047176658177893522247704645018580616287647177347262457165716021549729473768881575248449790206302268199224 : Int) * 1 * 135057048270176379989851144372043090476604891994553084551595967391089070063740776595065091422225095820527859308818212260688903857421875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogH0)) = N3.frac (-12097778760706437430113295638047176658177893522247704645018580616287647177347262457165716021549729473768881575248449790206302268199224) (135057048270176379989851144372043090476604891994553084551595967391089070063740776595065091422225095820527859308818212260688903857421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1845911002850175349777868522789610191421136925193259421436315863623330969382592823749660477777423180525534407339715025694905875878442793212890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1942651905284339739961641210616007550907612553691989702801423473254968510329968622086914080479717643438391101340847059662888576450980530931136349300537109375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47103411841 : Int) * (119296687877488623589901538240119579211133681710059714243347472829191082995045749482963312078918270035988141857579906700824071681 : Int) * (1942651905284339739961641210616007550907612553691989702801423473254968510329968622086914080479717643438391101340847059662888576450980530931136349300537109375 : Int) = (5619281020360578789747360044363762888669651702095551872707169707139945029200451700532533701946697167284399337309917112895271822476648174721 : Int) * 1052408215935 * 1845911002850175349777868522789610191421136925193259421436315863623330969382592823749660477777423180525534407339715025694905875878442793212890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G009082F00LogY) * q11EdgeS005G009082F00LogP6) = N3.frac (5619281020360578789747360044363762888669651702095551872707169707139945029200451700532533701946697167284399337309917112895271822476648174721) (1942651905284339739961641210616007550907612553691989702801423473254968510329968622086914080479717643438391101340847059662888576450980530931136349300537109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1052408215935 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-47103411841 : Int) * (-47103411841 : Int) * (1107563052967489587924225 : Int) = (2218731407062859009281 : Int) * 1052408215935 * 1052408215935 := by decide +kernel
  have hBridge37 : (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) = N3.frac (2218731407062859009281) (1107563052967489587924225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G009082F00LogY ^ 2) = (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogY) := pow_two q11EdgeS005G009082F00LogY
  have hBridge39 : (q11EdgeS005G009082F00LogY ^ 2) = N3.frac (2218731407062859009281) (1107563052967489587924225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1107563052967489587924225 - (2218731407062859009281 : Int) * 1) * (1107563052967489587924225 : Int) = (1105344321560426728914944 : Int) * 1 * 1107563052967489587924225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G009082F00LogY ^ 2)) = N3.frac (1105344321560426728914944) (1107563052967489587924225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1942651905284339739961641210616007550907612553691989702801423473254968510329968622086914080479717643438391101340847059662888576450980530931136349300537109375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1107563052967489587924225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1938760277820154741156917463118105832292447922521348681616454536894339508767339481903149459956530832242532681112862566745810719195207779815417446400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1105344321560426728914944 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (5619281020360578789747360044363762888669651702095551872707169707139945029200451700532533701946697167284399337309917112895271822476648174721 : Int) * 1107563052967489587924225 * (1938760277820154741156917463118105832292447922521348681616454536894339508767339481903149459956530832242532681112862566745810719195207779815417446400000000000 : Int) = (5619281020360578789747360044363762888669651702095551872707169707139945029200451700532533701946697167284399337309917112895271822476648174721 : Int) * 1942651905284339739961641210616007550907612553691989702801423473254968510329968622086914080479717643438391101340847059662888576450980530931136349300537109375 * (1105344321560426728914944 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G009082F00LogY) * q11EdgeS005G009082F00LogP6) / ((1 : Rat) - (q11EdgeS005G009082F00LogY ^ 2))) = N3.frac (5619281020360578789747360044363762888669651702095551872707169707139945029200451700532533701946697167284399337309917112895271822476648174721) (1938760277820154741156917463118105832292447922521348681616454536894339508767339481903149459956530832242532681112862566745810719195207779815417446400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1938760277820154741156917463118105832292447922521348681616454536894339508767339481903149459956530832242532681112862566745810719195207779815417446400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (969380138910077370578458731559052916146223961260674340808227268447169754383669740951574729978265416121266340556431283372905359597603889907708723200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (5619281020360578789747360044363762888669651702095551872707169707139945029200451700532533701946697167284399337309917112895271822476648174721 : Int) * (969380138910077370578458731559052916146223961260674340808227268447169754383669740951574729978265416121266340556431283372905359597603889907708723200000000000 : Int) = (5619281020360578789747360044363762888669651702095551872707169707139945029200451700532533701946697167284399337309917112895271822476648174721 : Int) * 1 * 1938760277820154741156917463118105832292447922521348681616454536894339508767339481903149459956530832242532681112862566745810719195207779815417446400000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G009082F00LogY) * q11EdgeS005G009082F00LogP6) / ((1 : Rat) - (q11EdgeS005G009082F00LogY ^ 2)))) = N3.frac (5619281020360578789747360044363762888669651702095551872707169707139945029200451700532533701946697167284399337309917112895271822476648174721) (969380138910077370578458731559052916146223961260674340808227268447169754383669740951574729978265416121266340556431283372905359597603889907708723200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G009082F00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G009082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G009082F00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G009082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1005304804095 : Int) * 549755813888 - (502652402047 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G009082F00LogUp - q11EdgeS005G009082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1005304804094 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (502652402047 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (1005304804094 : Int) = (1 : Int) * 1099511627776 * (502652402047 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082F00LogUp - q11EdgeS005G009082F00LogDown) / q11EdgeS005G009082F00LogDown) = N3.frac (1) (1005304804094) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (135057048270176379989851144372043090476604891994553084551595967391089070063740776595065091422225095820527859308818212260688903857421875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (969380138910077370578458731559052916146223961260674340808227268447169754383669740951574729978265416121266340556431283372905359597603889907708723200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (14928454139215191506908264466009414908651849003414384848446699934086414217508514010654250841665287408267501644569041763942742537803099904578714337280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-12097778760706437430113295638047176658177893522247704645018580616287647177347262457165716021549729473768881575248449790206302268199224 : Int) * 969380138910077370578458731559052916146223961260674340808227268447169754383669740951574729978265416121266340556431283372905359597603889907708723200000000000 - (5619281020360578789747360044363762888669651702095551872707169707139945029200451700532533701946697167284399337309917112895271822476648174721 : Int) * 135057048270176379989851144372043090476604891994553084551595967391089070063740776595065091422225095820527859308818212260688903857421875) * (14928454139215191506908264466009414908651849003414384848446699934086414217508514010654250841665287408267501644569041763942742537803099904578714337280000000000 : Int) = (-1337221105664119800488623664356956550207917033301671964872856207694678781955880113928401153484570506027026307340402371453964566327238860087514924233816171049 : Int) * 135057048270176379989851144372043090476604891994553084551595967391089070063740776595065091422225095820527859308818212260688903857421875 * 969380138910077370578458731559052916146223961260674340808227268447169754383669740951574729978265416121266340556431283372905359597603889907708723200000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F00LogY) * q11EdgeS005G009082F00LogP6) / ((1 : Rat) - (q11EdgeS005G009082F00LogY ^ 2))))) = N3.frac (-1337221105664119800488623664356956550207917033301671964872856207694678781955880113928401153484570506027026307340402371453964566327238860087514924233816171049) (14928454139215191506908264466009414908651849003414384848446699934086414217508514010654250841665287408267501644569041763942742537803099904578714337280000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G009082F00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14928454139215191506908264466009414908651849003414384848446699934086414217508514010654250841665287408267501644569041763942742537803099904578714337280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (728928424766366772798255100879365962336516064619843010178061520219063194214282910676477091878187861731811603738722742380016725478666987528257536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1337221105664119800488623664356956550207917033301671964872856207694678781955880113928401153484570506027026307340402371453964566327238860087514924233816171049 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14928454139215191506908264466009414908651849003414384848446699934086414217508514010654250841665287408267501644569041763942742537803099904578714337280000000000) * (728928424766366772798255100879365962336516064619843010178061520219063194214282910676477091878187861731811603738722742380016725478666987528257536000000000000000000000 : Int) = (945215365613612829885688183887969937669153938682797619848160170820610209631305055639659781806475521490157844753786390676359749659253623854977740652869546825762079899 : Int) * 14928454139215191506908264466009414908651849003414384848446699934086414217508514010654250841665287408267501644569041763942742537803099904578714337280000000000 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F00LogY) * q11EdgeS005G009082F00LogP6) / ((1 : Rat) - (q11EdgeS005G009082F00LogY ^ 2))))) + ((q11EdgeS005G009082F00LogK : Rat) * L2.lo)) = N3.frac (945215365613612829885688183887969937669153938682797619848160170820610209631305055639659781806475521490157844753786390676359749659253623854977740652869546825762079899) (728928424766366772798255100879365962336516064619843010178061520219063194214282910676477091878187861731811603738722742380016725478666987528257536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (135057048270176379989851144372043090476604891994553084551595967391089070063740776595065091422225095820527859308818212260688903857421875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (969380138910077370578458731559052916146223961260674340808227268447169754383669740951574729978265416121266340556431283372905359597603889907708723200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (24880756898691985844847107443349024847753081672357308080744499890144023695847523351090418069442145680445836074281736273237904229671833174297857228800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-12097778760706437430113295638047176658177893522247704645018580616287647177347262457165716021549729473768881575248449790206302268199224 : Int) * 969380138910077370578458731559052916146223961260674340808227268447169754383669740951574729978265416121266340556431283372905359597603889907708723200000000000 + (5619281020360578789747360044363762888669651702095551872707169707139945029200451700532533701946697167284399337309917112895271822476648174721 : Int) * 135057048270176379989851144372043090476604891994553084551595967391089070063740776595065091422225095820527859308818212260688903857421875) * (24880756898691985844847107443349024847753081672357308080744499890144023695847523351090418069442145680445836074281736273237904229671833174297857228800000000000 : Int) = (-2228701842773532712357947062085216376648712778162958323079306305252801837625088556696823756851096882708313812303549365157441628636319638188571319921753982737 : Int) * 135057048270176379989851144372043090476604891994553084551595967391089070063740776595065091422225095820527859308818212260688903857421875 * 969380138910077370578458731559052916146223961260674340808227268447169754383669740951574729978265416121266340556431283372905359597603889907708723200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F00LogY) * q11EdgeS005G009082F00LogP6) / ((1 : Rat) - (q11EdgeS005G009082F00LogY ^ 2))))) = N3.frac (-2228701842773532712357947062085216376648712778162958323079306305252801837625088556696823756851096882708313812303549365157441628636319638188571319921753982737) (24880756898691985844847107443349024847753081672357308080744499890144023695847523351090418069442145680445836074281736273237904229671833174297857228800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (24880756898691985844847107443349024847753081672357308080744499890144023695847523351090418069442145680445836074281736273237904229671833174297857228800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1005304804094 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (24880756898691985844847107443349024847753081672357308080744499890144023695847523351090418069442145680445836074281736273237904229671833174297857228800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-2228701842773532712357947062085216376648712778162958323079306305252801837625088556696823756851096882708313812303549365157441628636319638188571319921753982737 : Int) * 1005304804094 + (1 : Int) * 24880756898691985844847107443349024847753081672357308080744499890144023695847523351090418069442145680445836074281736273237904229671833174297857228800000000000) * (24880756898691985844847107443349024847753081672357308080744499890144023695847523351090418069442145680445836074281736273237904229671833174297857228800000000000 : Int) = (-2228701842748783246526919822652338318963972531536834075005483683032640664097612930126292801292805819128592983968631671666742390830715581932668804721753982737 : Int) * 24880756898691985844847107443349024847753081672357308080744499890144023695847523351090418069442145680445836074281736273237904229671833174297857228800000000000 * 1005304804094 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F00LogY) * q11EdgeS005G009082F00LogP6) / ((1 : Rat) - (q11EdgeS005G009082F00LogY ^ 2))))) + ((q11EdgeS005G009082F00LogUp - q11EdgeS005G009082F00LogDown) / q11EdgeS005G009082F00LogDown)) = N3.frac (-2228701842748783246526919822652338318963972531536834075005483683032640664097612930126292801292805819128592983968631671666742390830715581932668804721753982737) (24880756898691985844847107443349024847753081672357308080744499890144023695847523351090418069442145680445836074281736273237904229671833174297857228800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G009082F00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (24880756898691985844847107443349024847753081672357308080744499890144023695847523351090418069442145680445836074281736273237904229671833174297857228800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (242976141588788924266085033626455320778838688206614336726020506739687731404760970225492363959395953910603867912907580793338908492888995842752512000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-2228701842748783246526919822652338318963972531536834075005483683032640664097612930126292801292805819128592983968631671666742390830715581932668804721753982737 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 24880756898691985844847107443349024847753081672357308080744499890144023695847523351090418069442145680445836074281736273237904229671833174297857228800000000000) * (242976141588788924266085033626455320778838688206614336726020506739687731404760970225492363959395953910603867912907580793338908492888995842752512000000000000000000000 : Int) = (315071788538112640114928754639804822026491255005457122463821451729948246198621961185238128784839237022942898424480781645870797658519886246838269125116183271607500407 : Int) * 24880756898691985844847107443349024847753081672357308080744499890144023695847523351090418069442145680445836074281736273237904229671833174297857228800000000000 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F00LogY) * q11EdgeS005G009082F00LogP6) / ((1 : Rat) - (q11EdgeS005G009082F00LogY ^ 2))))) + ((q11EdgeS005G009082F00LogUp - q11EdgeS005G009082F00LogDown) / q11EdgeS005G009082F00LogDown)) + ((q11EdgeS005G009082F00LogK : Rat) * L2.hi)) = N3.frac (315071788538112640114928754639804822026491255005457122463821451729948246198621961185238128784839237022942898424480781645870797658519886246838269125116183271607500407) (242976141588788924266085033626455320778838688206614336726020506739687731404760970225492363959395953910603867912907580793338908492888995842752512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (728928424766366772798255100879365962336516064619843010178061520219063194214282910676477091878187861731811603738722742380016725478666987528257536000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1425757660058 : Int) * 728928424766366772798255100879365962336516064619843010178061520219063194214282910676477091878187861731811603738722742380016725478666987528257536000000000000000000000 ≤ (945215365613612829885688183887969937669153938682797619848160170820610209631305055639659781806475521490157844753786390676359749659253623854977740652869546825762079899 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (945215365613612829885688183887969937669153938682797619848160170820610209631305055639659781806475521490157844753786390676359749659253623854977740652869546825762079899 : Int) * 1099511627776 < ((1425757660058 : Int)+1) * 728928424766366772798255100879365962336516064619843010178061520219063194214282910676477091878187861731811603738722742380016725478666987528257536000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F00LogY) * q11EdgeS005G009082F00LogP6) / ((1 : Rat) - (q11EdgeS005G009082F00LogY ^ 2))))) + ((q11EdgeS005G009082F00LogK : Rat) * L2.lo))) = N3.frac (1425757660058) 1099511627776 := root129_rdn_cert (1425757660058 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (242976141588788924266085033626455320778838688206614336726020506739687731404760970225492363959395953910603867912907580793338908492888995842752512000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1425757660060 : Int)-1) * 242976141588788924266085033626455320778838688206614336726020506739687731404760970225492363959395953910603867912907580793338908492888995842752512000000000000000000000 < (315071788538112640114928754639804822026491255005457122463821451729948246198621961185238128784839237022942898424480781645870797658519886246838269125116183271607500407 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (315071788538112640114928754639804822026491255005457122463821451729948246198621961185238128784839237022942898424480781645870797658519886246838269125116183271607500407 : Int) * 1099511627776 ≤ (1425757660060 : Int) * 242976141588788924266085033626455320778838688206614336726020506739687731404760970225492363959395953910603867912907580793338908492888995842752512000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F00LogY) * q11EdgeS005G009082F00LogP6) / ((1 : Rat) - (q11EdgeS005G009082F00LogY ^ 2))))) + ((q11EdgeS005G009082F00LogUp - q11EdgeS005G009082F00LogDown) / q11EdgeS005G009082F00LogDown)) + ((q11EdgeS005G009082F00LogK : Rat) * L2.hi))) = N3.frac (1425757660060) 1099511627776 := root129_rup_cert (1425757660060 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G009082F00LogPositive.lo = N3.frac (712878830029) (549755813888) := by simp only [q11EdgeS005G009082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G009082F00LogPositive.hi = N3.frac (356439415015) (274877906944) := by simp only [q11EdgeS005G009082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1425757660058 : Int) * 549755813888 = (712878830029 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G009082F00LogY) * q11EdgeS005G009082F00LogP6) / ((1 : Rat) - (q11EdgeS005G009082F00LogY ^ 2))))) + ((q11EdgeS005G009082F00LogK : Rat) * L2.lo))) = q11EdgeS005G009082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1425757660060 : Int) * 274877906944 = (356439415015 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G009082F00LogY * q11EdgeS005G009082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G009082F00LogY) * q11EdgeS005G009082F00LogP6) / ((1 : Rat) - (q11EdgeS005G009082F00LogY ^ 2))))) + ((q11EdgeS005G009082F00LogUp - q11EdgeS005G009082F00LogDown) / q11EdgeS005G009082F00LogDown)) + ((q11EdgeS005G009082F00LogK : Rat) * L2.hi))) = q11EdgeS005G009082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G009082F00LogValue : QI := ⟨((712878830029 : Rat) / 549755813888), ((356439415015 : Rat) / 274877906944)⟩
theorem q11EdgeS005G009082F00LogValue_exact : logI q11EdgeS005G009082F00LogArgument = q11EdgeS005G009082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G009082F00LogArgument q11EdgeS005G009082F00LogK q11EdgeS005G009082F00LogPositive q11EdgeS005G009082F00LogValue q11EdgeS005G009082F00LogK_exact q11EdgeS005G009082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F00LogArgument = N3.frac (104032169933437500410169922817957088855321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28445248654619148752787401572908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28445248654619148752787401572908025000000 < (104032169933437500410169922817957088855321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G009082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082F00LogPositive.lo = N3.frac (712878830029) (549755813888) := by simp only [q11EdgeS005G009082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G009082F00LogPositive.hi = N3.frac (356439415015) (274877906944) := by simp only [q11EdgeS005G009082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G009082F00LogValue.lo = N3.frac (712878830029) (549755813888) := by simp only [q11EdgeS005G009082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G009082F00LogValue.hi = N3.frac (356439415015) (274877906944) := by simp only [q11EdgeS005G009082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (712878830029 : Int) * 549755813888 = (712878830029 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082F00LogPositive.lo = q11EdgeS005G009082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (356439415015 : Int) * 274877906944 = (356439415015 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G009082F00LogPositive.hi = q11EdgeS005G009082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G009082F00AtanMagnitude : Rat := ((12320507667229797041 : Rat) / 9170916143750000000)
def q11EdgeS005G009082F00AtanReduced : Rat := ((9170916143750000000 : Rat) / 12320507667229797041)
def q11EdgeS005G009082F00AtanRatio : Rat := ((-277858426689391123 : Rat) / 76794779100169188164)
def q11EdgeS005G009082F00AtanDown : Rat := ((-3978246629 : Rat) / 1099511627776)
def q11EdgeS005G009082F00AtanUp : Rat := ((-994561657 : Rat) / 274877906944)
def q11EdgeS005G009082F00AtanIndex : Nat := 3
theorem q11EdgeS005G009082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G009082F00AtanArgument = q11EdgeS005G009082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G009082F00AtanArgument = N3.frac (12320507667229797041) (9170916143750000000) := by simp only [q11EdgeS005G009082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9170916143750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 9170916143750000000 ≤ (12320507667229797041 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G009082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082F00AtanMagnitude = N3.frac (12320507667229797041) (9170916143750000000) := by simp only [q11EdgeS005G009082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (9170916143750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (9170916143750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12320507667229797041 : Int) * 9170916143750000000 = (12320507667229797041 : Int) * 9170916143750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082F00AtanArgument = q11EdgeS005G009082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082F00AtanMagnitude = q11EdgeS005G009082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G009082F00AtanMagnitude = N3.frac (12320507667229797041) (9170916143750000000) := by simp only [q11EdgeS005G009082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9170916143750000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9170916143750000000 < (12320507667229797041 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G009082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9170916143750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (12320507667229797041 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12320507667229797041 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9170916143750000000 * (12320507667229797041 : Int) = (9170916143750000000 : Int) * 1 * (12320507667229797041 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G009082F00AtanMagnitude) = N3.frac (9170916143750000000) (12320507667229797041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G009082F00AtanReduced = N3.frac (9170916143750000000) (12320507667229797041) := by simp only [q11EdgeS005G009082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (12320507667229797041 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (12320507667229797041 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9170916143750000000 : Int) * 12320507667229797041 = (9170916143750000000 : Int) * 12320507667229797041 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G009082F00AtanMagnitude) = q11EdgeS005G009082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G009082F00AtanIndex_exact : atIdx q11EdgeS005G009082F00AtanReduced = q11EdgeS005G009082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G009082F00AtanReduced = N3.frac (9170916143750000000) (12320507667229797041) := by simp only [q11EdgeS005G009082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (12320507667229797041 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 12320507667229797041 ≤ (9170916143750000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (12320507667229797041 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 12320507667229797041 ≤ (9170916143750000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (12320507667229797041 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 12320507667229797041 ≤ (9170916143750000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G009082F00AtanIndex]
theorem q11EdgeS005G009082F00AtanRatio_exact : (q11EdgeS005G009082F00AtanReduced - (q11EdgeS005G009082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082F00AtanReduced * ((q11EdgeS005G009082F00AtanIndex : Rat) / 4)) = q11EdgeS005G009082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G009082F00AtanReduced = N3.frac (9170916143750000000) (12320507667229797041) := by simp only [q11EdgeS005G009082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G009082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G009082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G009082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G009082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12320507667229797041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49282030668919188164 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9170916143750000000 : Int) * 4 - (3 : Int) * 12320507667229797041) * (49282030668919188164 : Int) = (-277858426689391123 : Int) * 12320507667229797041 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G009082F00AtanReduced - ((q11EdgeS005G009082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-277858426689391123) (49282030668919188164) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12320507667229797041 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12320507667229797041 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9170916143750000000 : Int) * (3 : Int) * (12320507667229797041 : Int) = (6878187107812500000 : Int) * 12320507667229797041 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082F00AtanReduced * ((q11EdgeS005G009082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (6878187107812500000) (12320507667229797041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (12320507667229797041 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12320507667229797041 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 12320507667229797041 + (6878187107812500000 : Int) * 1) * (12320507667229797041 : Int) = (19198694775042297041 : Int) * 1 * 12320507667229797041 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G009082F00AtanReduced * ((q11EdgeS005G009082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (19198694775042297041) (12320507667229797041) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49282030668919188164 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (12320507667229797041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (76794779100169188164 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19198694775042297041 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-277858426689391123 : Int) * 12320507667229797041 * (76794779100169188164 : Int) = (-277858426689391123 : Int) * 49282030668919188164 * (19198694775042297041 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G009082F00AtanReduced - ((q11EdgeS005G009082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082F00AtanReduced * ((q11EdgeS005G009082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-277858426689391123) (76794779100169188164) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G009082F00AtanRatio = N3.frac (-277858426689391123) (76794779100169188164) := by simp only [q11EdgeS005G009082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (76794779100169188164 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (76794779100169188164 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-277858426689391123 : Int) * 76794779100169188164 = (-277858426689391123 : Int) * 76794779100169188164 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082F00AtanReduced - ((q11EdgeS005G009082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082F00AtanReduced * ((q11EdgeS005G009082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082F00AtanDown_exact : rdn q11EdgeS005G009082F00AtanRatio = q11EdgeS005G009082F00AtanDown := by
  have hBridge1 : q11EdgeS005G009082F00AtanRatio = N3.frac (-277858426689391123) (76794779100169188164) := by simp only [q11EdgeS005G009082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (76794779100169188164 : Nat) := by decide +kernel
  have hInt3 : (-3978246629 : Int) * 76794779100169188164 ≤ (-277858426689391123 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-277858426689391123 : Int) * 1099511627776 < ((-3978246629 : Int)+1) * 76794779100169188164 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G009082F00AtanRatio) = N3.frac (-3978246629) 1099511627776 := root129_rdn_cert (-3978246629 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082F00AtanDown = N3.frac (-3978246629) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-3978246629 : Int) * 1099511627776 = (-3978246629 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G009082F00AtanRatio) = q11EdgeS005G009082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G009082F00AtanUp_exact : rup q11EdgeS005G009082F00AtanRatio = q11EdgeS005G009082F00AtanUp := by
  have hBridge1 : q11EdgeS005G009082F00AtanRatio = N3.frac (-277858426689391123) (76794779100169188164) := by simp only [q11EdgeS005G009082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (76794779100169188164 : Nat) := by decide +kernel
  have hInt3 : ((-3978246628 : Int)-1) * 76794779100169188164 < (-277858426689391123 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-277858426689391123 : Int) * 1099511627776 ≤ (-3978246628 : Int) * 76794779100169188164 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G009082F00AtanRatio) = N3.frac (-3978246628) 1099511627776 := root129_rup_cert (-3978246628 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082F00AtanUp = N3.frac (-994561657) (274877906944) := by simp only [q11EdgeS005G009082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-3978246628 : Int) * 274877906944 = (-994561657 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G009082F00AtanRatio) = q11EdgeS005G009082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G009082F00AtanH0 : Rat := ((1278208111857972831794430083210961622459135558031088465288119623691360874474083019998255233543519747815794877056565158085499 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G009082F00AtanH1 : Rat := ((352435092624737778851184301005483243046305918792281557794332296354856312324026654760594674566352781 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G009082F00AtanH2 : Rat := ((174916223781619731981790021798465220083718805844306567376342939592158009899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G009082F00AtanH3 : Rat := ((144687188870578389631095551133723644183964307593295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G009082F00AtanH4 : Rat := ((13298041577744750572995167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G009082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082F00AtanP1 : Rat := ((15826446241149863641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G009082F00AtanP2 : Rat := ((250476400624006647796556506072893776881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G009082F00AtanP3 : Rat := ((3964151289152557370760910956528439972372917627130628283721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G009082F00AtanP4 : Rat := ((62738427269557877821683108569728860266777650764413916462259378279977010088161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G009082F00AtanP5 : Rat := ((992926346435948378324143533947170786356815277505628934843194458498243226391628409180906538454201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G009082F00AtanP6 : Rat := ((15714495443289882516919905909646358612525763349102598374841327812302104901051069552360604899809699848641894073605841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G009082F00AtanH6_exact : hsum (-q11EdgeS005G009082F00AtanDown ^ 2) 6 0 = q11EdgeS005G009082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G009082F00AtanDown = N3.frac (-3978246629) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3978246629 : Int) * (-3978246629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15826446241149863641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F00AtanDown ^ 2) = (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) := pow_two q11EdgeS005G009082F00AtanDown
  have hBridge8 : (q11EdgeS005G009082F00AtanDown ^ 2) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F00AtanDown ^ 2)) = N3.frac (-15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G009082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G009082F00AtanH5_exact : hsum (-q11EdgeS005G009082F00AtanDown ^ 2) 5 1 = q11EdgeS005G009082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G009082F00AtanDown = N3.frac (-3978246629) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3978246629 : Int) * (-3978246629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15826446241149863641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F00AtanDown ^ 2) = (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) := pow_two q11EdgeS005G009082F00AtanDown
  have hBridge8 : (q11EdgeS005G009082F00AtanDown ^ 2) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F00AtanDown ^ 2)) = N3.frac (-15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-15826446241149863641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH6)) = q11EdgeS005G009082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F00AtanDown ^ 2) 5 0 q11EdgeS005G009082F00AtanH6 q11EdgeS005G009082F00AtanH5 q11EdgeS005G009082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_250f8188481c17f7 : q11EdgeS005G009082F00AtanH4 = N3.frac (13298041577744750572995167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F00AtanH4_exact : hsum (-q11EdgeS005G009082F00AtanDown ^ 2) 4 2 = q11EdgeS005G009082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G009082F00AtanDown = N3.frac (-3978246629) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3978246629 : Int) * (-3978246629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15826446241149863641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F00AtanDown ^ 2) = (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) := pow_two q11EdgeS005G009082F00AtanDown
  have hBridge8 : (q11EdgeS005G009082F00AtanDown ^ 2) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F00AtanDown ^ 2)) = N3.frac (-15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F00AtanH4 = N3.frac (13298041577744750572995167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_250f8188481c17f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15826446241149863641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15826446241149863641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH5) = N3.frac (-15826446241149863641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15826446241149863641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298041577744750572995167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH5)) = N3.frac (13298041577744750572995167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298041577744750572995167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298041577744750572995167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH5)) = q11EdgeS005G009082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F00AtanDown ^ 2) 4 1 q11EdgeS005G009082F00AtanH5 q11EdgeS005G009082F00AtanH4 q11EdgeS005G009082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_612c49daf54cda55 : q11EdgeS005G009082F00AtanH3 = N3.frac (144687188870578389631095551133723644183964307593295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F00AtanH3_exact : hsum (-q11EdgeS005G009082F00AtanDown ^ 2) 3 3 = q11EdgeS005G009082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G009082F00AtanDown = N3.frac (-3978246629) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3978246629 : Int) * (-3978246629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15826446241149863641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F00AtanDown ^ 2) = (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) := pow_two q11EdgeS005G009082F00AtanDown
  have hBridge8 : (q11EdgeS005G009082F00AtanDown ^ 2) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F00AtanDown ^ 2)) = N3.frac (-15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F00AtanH3 = N3.frac (144687188870578389631095551133723644183964307593295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_612c49daf54cda55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F00AtanH4 = N3.frac (13298041577744750572995167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_250f8188481c17f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15826446241149863641 : Int) * (13298041577744750572995167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-210460740142753009892472169767823139002023047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH4) = N3.frac (-210460740142753009892472169767823139002023047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-210460740142753009892472169767823139002023047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144687188870578389631095551133723644183964307593295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH4)) = N3.frac (144687188870578389631095551133723644183964307593295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144687188870578389631095551133723644183964307593295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144687188870578389631095551133723644183964307593295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH4)) = q11EdgeS005G009082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F00AtanDown ^ 2) 3 2 q11EdgeS005G009082F00AtanH4 q11EdgeS005G009082F00AtanH3 q11EdgeS005G009082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_80573f10c07efbb6 : q11EdgeS005G009082F00AtanH2 = N3.frac (174916223781619731981790021798465220083718805844306567376342939592158009899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F00AtanH2_exact : hsum (-q11EdgeS005G009082F00AtanDown ^ 2) 2 4 = q11EdgeS005G009082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G009082F00AtanDown = N3.frac (-3978246629) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3978246629 : Int) * (-3978246629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15826446241149863641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F00AtanDown ^ 2) = (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) := pow_two q11EdgeS005G009082F00AtanDown
  have hBridge8 : (q11EdgeS005G009082F00AtanDown ^ 2) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F00AtanDown ^ 2)) = N3.frac (-15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F00AtanH2 = N3.frac (174916223781619731981790021798465220083718805844306567376342939592158009899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_80573f10c07efbb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F00AtanH3 = N3.frac (144687188870578389631095551133723644183964307593295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_612c49daf54cda55
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15826446241149863641 : Int) * (144687188870578389631095551133723644183964307593295 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-327126288063329391286155016742596640419989275941895539214867162269585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH3) = N3.frac (-327126288063329391286155016742596640419989275941895539214867162269585) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-327126288063329391286155016742596640419989275941895539214867162269585 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174916223781619731981790021798465220083718805844306567376342939592158009899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH3)) = N3.frac (174916223781619731981790021798465220083718805844306567376342939592158009899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174916223781619731981790021798465220083718805844306567376342939592158009899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174916223781619731981790021798465220083718805844306567376342939592158009899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH3)) = q11EdgeS005G009082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F00AtanDown ^ 2) 2 3 q11EdgeS005G009082F00AtanH3 q11EdgeS005G009082F00AtanH2 q11EdgeS005G009082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4d14e085e57ade56 : q11EdgeS005G009082F00AtanH1 = N3.frac (352435092624737778851184301005483243046305918792281557794332296354856312324026654760594674566352781) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F00AtanH1_exact : hsum (-q11EdgeS005G009082F00AtanDown ^ 2) 1 5 = q11EdgeS005G009082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G009082F00AtanDown = N3.frac (-3978246629) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3978246629 : Int) * (-3978246629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15826446241149863641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F00AtanDown ^ 2) = (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) := pow_two q11EdgeS005G009082F00AtanDown
  have hBridge8 : (q11EdgeS005G009082F00AtanDown ^ 2) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F00AtanDown ^ 2)) = N3.frac (-15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F00AtanH1 = N3.frac (352435092624737778851184301005483243046305918792281557794332296354856312324026654760594674566352781) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d14e085e57ade56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F00AtanH2 = N3.frac (174916223781619731981790021798465220083718805844306567376342939592158009899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_80573f10c07efbb6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-15826446241149863641 : Int) * (174916223781619731981790021798465220083718805844306567376342939592158009899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2768302212384743994280512492855863140327396566149246929568935809942429779035993194069778182259 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH2) = N3.frac (-2768302212384743994280512492855863140327396566149246929568935809942429779035993194069778182259) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2768302212384743994280512492855863140327396566149246929568935809942429779035993194069778182259 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352435092624737778851184301005483243046305918792281557794332296354856312324026654760594674566352781 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH2)) = N3.frac (352435092624737778851184301005483243046305918792281557794332296354856312324026654760594674566352781) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352435092624737778851184301005483243046305918792281557794332296354856312324026654760594674566352781 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352435092624737778851184301005483243046305918792281557794332296354856312324026654760594674566352781 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH2)) = q11EdgeS005G009082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F00AtanDown ^ 2) 1 4 q11EdgeS005G009082F00AtanH2 q11EdgeS005G009082F00AtanH1 q11EdgeS005G009082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_72e278996a8c103d : q11EdgeS005G009082F00AtanH0 = N3.frac (1278208111857972831794430083210961622459135558031088465288119623691360874474083019998255233543519747815794877056565158085499) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F00AtanH0_exact : hsum (-q11EdgeS005G009082F00AtanDown ^ 2) 0 6 = q11EdgeS005G009082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G009082F00AtanDown = N3.frac (-3978246629) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3978246629 : Int) * (-3978246629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15826446241149863641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082F00AtanDown ^ 2) = (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) := pow_two q11EdgeS005G009082F00AtanDown
  have hBridge8 : (q11EdgeS005G009082F00AtanDown ^ 2) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082F00AtanDown ^ 2)) = N3.frac (-15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082F00AtanH0 = N3.frac (1278208111857972831794430083210961622459135558031088465288119623691360874474083019998255233543519747815794877056565158085499) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72e278996a8c103d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082F00AtanH1 = N3.frac (352435092624737778851184301005483243046305918792281557794332296354856312324026654760594674566352781) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d14e085e57ade56
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-15826446241149863641 : Int) * (352435092624737778851184301005483243046305918792281557794332296354856312324026654760594674566352781 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-5577795046920085249906930529255334068809419377173563056757796259698424253371343419216330148478744977193069944851135621 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH1) = N3.frac (-5577795046920085249906930529255334068809419377173563056757796259698424253371343419216330148478744977193069944851135621) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-5577795046920085249906930529255334068809419377173563056757796259698424253371343419216330148478744977193069944851135621 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278208111857972831794430083210961622459135558031088465288119623691360874474083019998255233543519747815794877056565158085499 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH1)) = N3.frac (1278208111857972831794430083210961622459135558031088465288119623691360874474083019998255233543519747815794877056565158085499) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278208111857972831794430083210961622459135558031088465288119623691360874474083019998255233543519747815794877056565158085499 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278208111857972831794430083210961622459135558031088465288119623691360874474083019998255233543519747815794877056565158085499 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082F00AtanDown ^ 2)) * q11EdgeS005G009082F00AtanH1)) = q11EdgeS005G009082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082F00AtanDown ^ 2) 0 5 q11EdgeS005G009082F00AtanH1 q11EdgeS005G009082F00AtanH0 q11EdgeS005G009082F00AtanH1_exact hBridge33
theorem q11EdgeS005G009082F00AtanP0_exact : (q11EdgeS005G009082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G009082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7a28d56a2623bd08 : q11EdgeS005G009082F00AtanP1 = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F00AtanP1_exact : (q11EdgeS005G009082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G009082F00AtanP1 = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a28d56a2623bd08
  have hBridge2 : q11EdgeS005G009082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082F00AtanDown = N3.frac (-3978246629) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3978246629 : Int) * (-3978246629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15826446241149863641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F00AtanDown ^ 2) = (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) := pow_two q11EdgeS005G009082F00AtanDown
  have hBridge10 : (q11EdgeS005G009082F00AtanDown ^ 2) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15826446241149863641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15826446241149863641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F00AtanP0 * (q11EdgeS005G009082F00AtanDown ^ 2)) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15826446241149863641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15826446241149863641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F00AtanP0 * (q11EdgeS005G009082F00AtanDown ^ 2)) = q11EdgeS005G009082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F00AtanDown ^ 2) 0 q11EdgeS005G009082F00AtanP0 q11EdgeS005G009082F00AtanP1 q11EdgeS005G009082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_23adf06fa743a281 : q11EdgeS005G009082F00AtanP2 = N3.frac (250476400624006647796556506072893776881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F00AtanP2_exact : (q11EdgeS005G009082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G009082F00AtanP2 = N3.frac (250476400624006647796556506072893776881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23adf06fa743a281
  have hBridge2 : q11EdgeS005G009082F00AtanP1 = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a28d56a2623bd08
  have hBridge3 : q11EdgeS005G009082F00AtanDown = N3.frac (-3978246629) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3978246629 : Int) * (-3978246629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15826446241149863641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F00AtanDown ^ 2) = (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) := pow_two q11EdgeS005G009082F00AtanDown
  have hBridge10 : (q11EdgeS005G009082F00AtanDown ^ 2) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15826446241149863641 : Int) * (15826446241149863641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (250476400624006647796556506072893776881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F00AtanP1 * (q11EdgeS005G009082F00AtanDown ^ 2)) = N3.frac (250476400624006647796556506072893776881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250476400624006647796556506072893776881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (250476400624006647796556506072893776881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F00AtanP1 * (q11EdgeS005G009082F00AtanDown ^ 2)) = q11EdgeS005G009082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F00AtanDown ^ 2) 1 q11EdgeS005G009082F00AtanP1 q11EdgeS005G009082F00AtanP2 q11EdgeS005G009082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_456ab7611ef3f73a : q11EdgeS005G009082F00AtanP3 = N3.frac (3964151289152557370760910956528439972372917627130628283721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F00AtanP3_exact : (q11EdgeS005G009082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G009082F00AtanP3 = N3.frac (3964151289152557370760910956528439972372917627130628283721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_456ab7611ef3f73a
  have hBridge2 : q11EdgeS005G009082F00AtanP2 = N3.frac (250476400624006647796556506072893776881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23adf06fa743a281
  have hBridge3 : q11EdgeS005G009082F00AtanDown = N3.frac (-3978246629) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3978246629 : Int) * (-3978246629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15826446241149863641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F00AtanDown ^ 2) = (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) := pow_two q11EdgeS005G009082F00AtanDown
  have hBridge10 : (q11EdgeS005G009082F00AtanDown ^ 2) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (250476400624006647796556506072893776881 : Int) * (15826446241149863641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3964151289152557370760910956528439972372917627130628283721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F00AtanP2 * (q11EdgeS005G009082F00AtanDown ^ 2)) = N3.frac (3964151289152557370760910956528439972372917627130628283721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3964151289152557370760910956528439972372917627130628283721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3964151289152557370760910956528439972372917627130628283721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F00AtanP2 * (q11EdgeS005G009082F00AtanDown ^ 2)) = q11EdgeS005G009082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F00AtanDown ^ 2) 2 q11EdgeS005G009082F00AtanP2 q11EdgeS005G009082F00AtanP3 q11EdgeS005G009082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_006539ec7570413e : q11EdgeS005G009082F00AtanP4 = N3.frac (62738427269557877821683108569728860266777650764413916462259378279977010088161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F00AtanP4_exact : (q11EdgeS005G009082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G009082F00AtanP4 = N3.frac (62738427269557877821683108569728860266777650764413916462259378279977010088161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_006539ec7570413e
  have hBridge2 : q11EdgeS005G009082F00AtanP3 = N3.frac (3964151289152557370760910956528439972372917627130628283721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_456ab7611ef3f73a
  have hBridge3 : q11EdgeS005G009082F00AtanDown = N3.frac (-3978246629) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3978246629 : Int) * (-3978246629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15826446241149863641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F00AtanDown ^ 2) = (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) := pow_two q11EdgeS005G009082F00AtanDown
  have hBridge10 : (q11EdgeS005G009082F00AtanDown ^ 2) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3964151289152557370760910956528439972372917627130628283721 : Int) * (15826446241149863641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (62738427269557877821683108569728860266777650764413916462259378279977010088161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F00AtanP3 * (q11EdgeS005G009082F00AtanDown ^ 2)) = N3.frac (62738427269557877821683108569728860266777650764413916462259378279977010088161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62738427269557877821683108569728860266777650764413916462259378279977010088161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (62738427269557877821683108569728860266777650764413916462259378279977010088161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F00AtanP3 * (q11EdgeS005G009082F00AtanDown ^ 2)) = q11EdgeS005G009082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F00AtanDown ^ 2) 3 q11EdgeS005G009082F00AtanP3 q11EdgeS005G009082F00AtanP4 q11EdgeS005G009082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_427c9d477ba0ee93 : q11EdgeS005G009082F00AtanP5 = N3.frac (992926346435948378324143533947170786356815277505628934843194458498243226391628409180906538454201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F00AtanP5_exact : (q11EdgeS005G009082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G009082F00AtanP5 = N3.frac (992926346435948378324143533947170786356815277505628934843194458498243226391628409180906538454201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_427c9d477ba0ee93
  have hBridge2 : q11EdgeS005G009082F00AtanP4 = N3.frac (62738427269557877821683108569728860266777650764413916462259378279977010088161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_006539ec7570413e
  have hBridge3 : q11EdgeS005G009082F00AtanDown = N3.frac (-3978246629) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3978246629 : Int) * (-3978246629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15826446241149863641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F00AtanDown ^ 2) = (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) := pow_two q11EdgeS005G009082F00AtanDown
  have hBridge10 : (q11EdgeS005G009082F00AtanDown ^ 2) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62738427269557877821683108569728860266777650764413916462259378279977010088161 : Int) * (15826446241149863641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (992926346435948378324143533947170786356815277505628934843194458498243226391628409180906538454201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F00AtanP4 * (q11EdgeS005G009082F00AtanDown ^ 2)) = N3.frac (992926346435948378324143533947170786356815277505628934843194458498243226391628409180906538454201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (992926346435948378324143533947170786356815277505628934843194458498243226391628409180906538454201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (992926346435948378324143533947170786356815277505628934843194458498243226391628409180906538454201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F00AtanP4 * (q11EdgeS005G009082F00AtanDown ^ 2)) = q11EdgeS005G009082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F00AtanDown ^ 2) 4 q11EdgeS005G009082F00AtanP4 q11EdgeS005G009082F00AtanP5 q11EdgeS005G009082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_661bb1cc7e612b55 : q11EdgeS005G009082F00AtanP6 = N3.frac (15714495443289882516919905909646358612525763349102598374841327812302104901051069552360604899809699848641894073605841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F00AtanP6_exact : (q11EdgeS005G009082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G009082F00AtanP6 = N3.frac (15714495443289882516919905909646358612525763349102598374841327812302104901051069552360604899809699848641894073605841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_661bb1cc7e612b55
  have hBridge2 : q11EdgeS005G009082F00AtanP5 = N3.frac (992926346435948378324143533947170786356815277505628934843194458498243226391628409180906538454201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_427c9d477ba0ee93
  have hBridge3 : q11EdgeS005G009082F00AtanDown = N3.frac (-3978246629) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3978246629 : Int) * (-3978246629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15826446241149863641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082F00AtanDown ^ 2) = (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanDown) := pow_two q11EdgeS005G009082F00AtanDown
  have hBridge10 : (q11EdgeS005G009082F00AtanDown ^ 2) = N3.frac (15826446241149863641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (992926346435948378324143533947170786356815277505628934843194458498243226391628409180906538454201 : Int) * (15826446241149863641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (15714495443289882516919905909646358612525763349102598374841327812302104901051069552360604899809699848641894073605841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082F00AtanP5 * (q11EdgeS005G009082F00AtanDown ^ 2)) = N3.frac (15714495443289882516919905909646358612525763349102598374841327812302104901051069552360604899809699848641894073605841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15714495443289882516919905909646358612525763349102598374841327812302104901051069552360604899809699848641894073605841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (15714495443289882516919905909646358612525763349102598374841327812302104901051069552360604899809699848641894073605841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082F00AtanP5 * (q11EdgeS005G009082F00AtanDown ^ 2)) = q11EdgeS005G009082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082F00AtanDown ^ 2) 5 q11EdgeS005G009082F00AtanP5 q11EdgeS005G009082F00AtanP6 q11EdgeS005G009082F00AtanP5_exact hBridge19
def q11EdgeS005G009082F00AtanSeries : QI := ⟨((-79916467401289431252174051674310756422286398199738505232603246705448433406111067274381168717080737379015409259363020516867954870113443648413378883140546441403 : Rat) / (6435 * 2 ^ 520)), ((-79916467381200979330890641665308287271428906224811460959917590022984676693054773164537722094735184560185149736906046330820985118828518113843926227509938769733 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G009082F00AtanShifted : QI := ⟨((1347866589302680632880350232259921023457547761182620373544516247876532286457140160644543245456430211508504344694998482559279021500008137412432903506407610539099484990499510837 : Rat) / (613689422607421875 * 2 ^ 520)), ((1347866589304596416947825636663652627643492486009048923020114589318704798689709185711850997285093800143618499049693345327136231719695314612302430622422062135658719317436868043 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G009082F00AtanPositive : QI := ⟨((1960900979046903144476884167317118580489283630266940585249568600205954794765248193232235566672032964354478190378571382445753656203123556160140965374522929884839126358583990837 : Rat) / (613689422607421875 * 2 ^ 520)), ((1960900979048818928554891706001756021141995792942911934997423987431270867957979708276392628990628593369929266255324841839243844328991157888482649013473767733547445223040165323 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G009082F00AtanValue : QI := ⟨((1023550103841 : Rat) / 1099511627776), ((1023550103843 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dfde79169e850568 : q11EdgeS005G009082F00AtanSeries.lo = N3.frac (-79916467401289431252174051674310756422286398199738505232603246705448433406111067274381168717080737379015409259363020516867954870113443648413378883140546441403) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f57129fc2739f1a2 : q11EdgeS005G009082F00AtanSeries.hi = N3.frac (-79916467381200979330890641665308287271428906224811460959917590022984676693054773164537722094735184560185149736906046330820985118828518113843926227509938769733) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F00AtanSeries_exact : atser q11EdgeS005G009082F00AtanRatio = q11EdgeS005G009082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G009082F00AtanRatio q11EdgeS005G009082F00AtanDown q11EdgeS005G009082F00AtanUp q11EdgeS005G009082F00AtanH0 q11EdgeS005G009082F00AtanP6 q11EdgeS005G009082F00AtanSeries
    q11EdgeS005G009082F00AtanDown_exact q11EdgeS005G009082F00AtanUp_exact q11EdgeS005G009082F00AtanH0_exact q11EdgeS005G009082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F00AtanDown = N3.frac (-3978246629) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082F00AtanUp = N3.frac (-994561657) (274877906944) := by simp only [q11EdgeS005G009082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082F00AtanH0 = N3.frac (1278208111857972831794430083210961622459135558031088465288119623691360874474083019998255233543519747815794877056565158085499) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72e278996a8c103d
  have hBridge7 : q11EdgeS005G009082F00AtanP6 = N3.frac (15714495443289882516919905909646358612525763349102598374841327812302104901051069552360604899809699848641894073605841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_661bb1cc7e612b55
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-3978246629 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-3978246629 : Int) * (1278208111857972831794430083210961622459135558031088465288119623691360874474083019998255233543519747815794877056565158085499 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-5085027112159435344859775499510197570396426723991211564233245406698904935299012922174198468726115161543116082605749782472488490532871 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanH0) = N3.frac (-5085027112159435344859775499510197570396426723991211564233245406698904935299012922174198468726115161543116082605749782472488490532871) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G009082F00AtanDown) = N3.frac (3978246629) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3978246629) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3978246629 : Int) * (15714495443289882516919905909646358612525763349102598374841327812302104901051069552360604899809699848641894073605841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (62516138523703835792742651148047804732405735219219162159853390779174793552210796003523115435068821164361425326497514832959989 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G009082F00AtanDown) * q11EdgeS005G009082F00AtanP6) = N3.frac (62516138523703835792742651148047804732405735219219162159853390779174793552210796003523115435068821164361425326497514832959989) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (62516138523703835792742651148047804732405735219219162159853390779174793552210796003523115435068821164361425326497514832959989 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (62516138523703835792742651148047804732405735219219162159853390779174793552210796003523115435068821164361425326497514832959989 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G009082F00AtanDown) * q11EdgeS005G009082F00AtanP6) / (13 : Rat)) = N3.frac (62516138523703835792742651148047804732405735219219162159853390779174793552210796003523115435068821164361425326497514832959989) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-5085027112159435344859775499510197570396426723991211564233245406698904935299012922174198468726115161543116082605749782472488490532871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (62516138523703835792742651148047804732405735219219162159853390779174793552210796003523115435068821164361425326497514832959989 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-79916467401289431252174051674310756422286398199738505232603246705448433406111067274381168717080737379015409259363020516867954870113443648413378883140546441403 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanH0) - (((-q11EdgeS005G009082F00AtanDown) * q11EdgeS005G009082F00AtanP6) / (13 : Rat))) = N3.frac (-79916467401289431252174051674310756422286398199738505232603246705448433406111067274381168717080737379015409259363020516867954870113443648413378883140546441403) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-5085027112159435344859775499510197570396426723991211564233245406698904935299012922174198468726115161543116082605749782472488490532871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (62516138523703835792742651148047804732405735219219162159853390779174793552210796003523115435068821164361425326497514832959989 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-79916467401289431252174051674248865445147931402303690007966679378763351728244040303842913860209354333398720571319532632587236737160725837340146343455916052293 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanH0) + (((-q11EdgeS005G009082F00AtanDown) * q11EdgeS005G009082F00AtanP6) / (13 : Rat))) = N3.frac (-79916467401289431252174051674248865445147931402303690007966679378763351728244040303842913860209354333398720571319532632587236737160725837340146343455916052293) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-994561657 : Int) * 1099511627776 - (-3978246629 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G009082F00AtanUp - q11EdgeS005G009082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-79916467401289431252174051674248865445147931402303690007966679378763351728244040303842913860209354333398720571319532632587236737160725837340146343455916052293 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-79916467381200979330890641665308287271428906224811460959917590022984676693054773164537722094735184560185149736906046330820985118828518113843926227509938769733 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanH0) + (((-q11EdgeS005G009082F00AtanDown) * q11EdgeS005G009082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G009082F00AtanUp - q11EdgeS005G009082F00AtanDown)) = N3.frac (-79916467381200979330890641665308287271428906224811460959917590022984676693054773164537722094735184560185149736906046330820985118828518113843926227509938769733) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G009082F00AtanSeries.lo = N3.frac (-79916467401289431252174051674310756422286398199738505232603246705448433406111067274381168717080737379015409259363020516867954870113443648413378883140546441403) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfde79169e850568
  have hBridge53 : q11EdgeS005G009082F00AtanSeries.hi = N3.frac (-79916467381200979330890641665308287271428906224811460959917590022984676693054773164537722094735184560185149736906046330820985118828518113843926227509938769733) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f57129fc2739f1a2
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-79916467401289431252174051674310756422286398199738505232603246705448433406111067274381168717080737379015409259363020516867954870113443648413378883140546441403 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-79916467401289431252174051674310756422286398199738505232603246705448433406111067274381168717080737379015409259363020516867954870113443648413378883140546441403 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanH0) - (((-q11EdgeS005G009082F00AtanDown) * q11EdgeS005G009082F00AtanP6) / (13 : Rat))) = q11EdgeS005G009082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-79916467381200979330890641665308287271428906224811460959917590022984676693054773164537722094735184560185149736906046330820985118828518113843926227509938769733 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-79916467381200979330890641665308287271428906224811460959917590022984676693054773164537722094735184560185149736906046330820985118828518113843926227509938769733 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G009082F00AtanDown * q11EdgeS005G009082F00AtanH0) + (((-q11EdgeS005G009082F00AtanDown) * q11EdgeS005G009082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G009082F00AtanUp - q11EdgeS005G009082F00AtanDown)) = q11EdgeS005G009082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_14eac707773853d7 : q11EdgeS005G009082F00AtanShifted.lo = N3.frac (1347866589302680632880350232259921023457547761182620373544516247876532286457140160644543245456430211508504344694998482559279021500008137412432903506407610539099484990499510837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_815e2f492bfcc5b9 : q11EdgeS005G009082F00AtanShifted.hi = N3.frac (1347866589304596416947825636663652627643492486009048923020114589318704798689709185711850997285093800143618499049693345327136231719695314612302430622422062135658719317436868043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F00AtanShifted_exact : atanS q11EdgeS005G009082F00AtanReduced = q11EdgeS005G009082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G009082F00AtanReduced q11EdgeS005G009082F00AtanRatio q11EdgeS005G009082F00AtanIndex q11EdgeS005G009082F00AtanSeries q11EdgeS005G009082F00AtanShifted
    q11EdgeS005G009082F00AtanIndex_exact q11EdgeS005G009082F00AtanRatio_exact q11EdgeS005G009082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082F00AtanSeries.lo = N3.frac (-79916467401289431252174051674310756422286398199738505232603246705448433406111067274381168717080737379015409259363020516867954870113443648413378883140546441403) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfde79169e850568
  have hBridge9 : q11EdgeS005G009082F00AtanSeries.hi = N3.frac (-79916467381200979330890641665308287271428906224811460959917590022984676693054773164537722094735184560185149736906046330820985118828518113843926227509938769733) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f57129fc2739f1a2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-79916467401289431252174051674310756422286398199738505232603246705448433406111067274381168717080737379015409259363020516867954870113443648413378883140546441403 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1347866589302680632880350232259921023457547761182620373544516247876532286457140160644543245456430211508504344694998482559279021500008137412432903506407610539099484990499510837 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G009082F00AtanSeries.lo) = N3.frac (1347866589302680632880350232259921023457547761182620373544516247876532286457140160644543245456430211508504344694998482559279021500008137412432903506407610539099484990499510837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-79916467381200979330890641665308287271428906224811460959917590022984676693054773164537722094735184560185149736906046330820985118828518113843926227509938769733 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1347866589304596416947825636663652627643492486009048923020114589318704798689709185711850997285093800143618499049693345327136231719695314612302430622422062135658719317436868043 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G009082F00AtanSeries.hi) = N3.frac (1347866589304596416947825636663652627643492486009048923020114589318704798689709185711850997285093800143618499049693345327136231719695314612302430622422062135658719317436868043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G009082F00AtanShifted.lo = N3.frac (1347866589302680632880350232259921023457547761182620373544516247876532286457140160644543245456430211508504344694998482559279021500008137412432903506407610539099484990499510837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14eac707773853d7
  have hBridge21 : q11EdgeS005G009082F00AtanShifted.hi = N3.frac (1347866589304596416947825636663652627643492486009048923020114589318704798689709185711850997285093800143618499049693345327136231719695314612302430622422062135658719317436868043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_815e2f492bfcc5b9
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1347866589302680632880350232259921023457547761182620373544516247876532286457140160644543245456430211508504344694998482559279021500008137412432903506407610539099484990499510837 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1347866589302680632880350232259921023457547761182620373544516247876532286457140160644543245456430211508504344694998482559279021500008137412432903506407610539099484990499510837 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G009082F00AtanSeries.lo) = q11EdgeS005G009082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (1347866589304596416947825636663652627643492486009048923020114589318704798689709185711850997285093800143618499049693345327136231719695314612302430622422062135658719317436868043 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1347866589304596416947825636663652627643492486009048923020114589318704798689709185711850997285093800143618499049693345327136231719695314612302430622422062135658719317436868043 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G009082F00AtanSeries.hi) = q11EdgeS005G009082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G009082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_aac0ba2b6c573750 : q11EdgeS005G009082F00AtanPositive.lo = N3.frac (1960900979046903144476884167317118580489283630266940585249568600205954794765248193232235566672032964354478190378571382445753656203123556160140965374522929884839126358583990837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_500cd8cd2b305547 : q11EdgeS005G009082F00AtanPositive.hi = N3.frac (1960900979048818928554891706001756021141995792942911934997423987431270867957979708276392628990628593369929266255324841839243844328991157888482649013473767733547445223040165323) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082F00AtanPositive_exact : atanP q11EdgeS005G009082F00AtanMagnitude = q11EdgeS005G009082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082F00AtanMagnitude q11EdgeS005G009082F00AtanReduced q11EdgeS005G009082F00AtanShifted q11EdgeS005G009082F00AtanPositive
    q11EdgeS005G009082F00AtanReduced_exact q11EdgeS005G009082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F00AtanMagnitude = N3.frac (12320507667229797041) (9170916143750000000) := by simp only [q11EdgeS005G009082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9170916143750000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9170916143750000000 < (12320507667229797041 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G009082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G009082F00AtanShifted.lo = N3.frac (1347866589302680632880350232259921023457547761182620373544516247876532286457140160644543245456430211508504344694998482559279021500008137412432903506407610539099484990499510837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14eac707773853d7
  have hBridge24 : q11EdgeS005G009082F00AtanShifted.hi = N3.frac (1347866589304596416947825636663652627643492486009048923020114589318704798689709185711850997285093800143618499049693345327136231719695314612302430622422062135658719317436868043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_815e2f492bfcc5b9
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1347866589304596416947825636663652627643492486009048923020114589318704798689709185711850997285093800143618499049693345327136231719695314612302430622422062135658719317436868043 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1960900979046903144476884167317118580489283630266940585249568600205954794765248193232235566672032964354478190378571382445753656203123556160140965374522929884839126358583990837 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G009082F00AtanShifted.hi) = N3.frac (1960900979046903144476884167317118580489283630266940585249568600205954794765248193232235566672032964354478190378571382445753656203123556160140965374522929884839126358583990837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1347866589302680632880350232259921023457547761182620373544516247876532286457140160644543245456430211508504344694998482559279021500008137412432903506407610539099484990499510837 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1960900979048818928554891706001756021141995792942911934997423987431270867957979708276392628990628593369929266255324841839243844328991157888482649013473767733547445223040165323 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G009082F00AtanShifted.lo) = N3.frac (1960900979048818928554891706001756021141995792942911934997423987431270867957979708276392628990628593369929266255324841839243844328991157888482649013473767733547445223040165323) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G009082F00AtanPositive.lo = N3.frac (1960900979046903144476884167317118580489283630266940585249568600205954794765248193232235566672032964354478190378571382445753656203123556160140965374522929884839126358583990837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aac0ba2b6c573750
  have hBridge46 : q11EdgeS005G009082F00AtanPositive.hi = N3.frac (1960900979048818928554891706001756021141995792942911934997423987431270867957979708276392628990628593369929266255324841839243844328991157888482649013473767733547445223040165323) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_500cd8cd2b305547
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (1960900979046903144476884167317118580489283630266940585249568600205954794765248193232235566672032964354478190378571382445753656203123556160140965374522929884839126358583990837 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1960900979046903144476884167317118580489283630266940585249568600205954794765248193232235566672032964354478190378571382445753656203123556160140965374522929884839126358583990837 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G009082F00AtanShifted.hi) = q11EdgeS005G009082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (1960900979048818928554891706001756021141995792942911934997423987431270867957979708276392628990628593369929266255324841839243844328991157888482649013473767733547445223040165323 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1960900979048818928554891706001756021141995792942911934997423987431270867957979708276392628990628593369929266255324841839243844328991157888482649013473767733547445223040165323 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G009082F00AtanShifted.lo) = q11EdgeS005G009082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G009082F00AtanValue_exact : atanI q11EdgeS005G009082F00AtanArgument = q11EdgeS005G009082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G009082F00AtanArgument q11EdgeS005G009082F00AtanMagnitude q11EdgeS005G009082F00AtanPositive q11EdgeS005G009082F00AtanValue
    q11EdgeS005G009082F00AtanMagnitude_exact q11EdgeS005G009082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F00AtanArgument = N3.frac (12320507667229797041) (9170916143750000000) := by simp only [q11EdgeS005G009082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9170916143750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 9170916143750000000 ≤ (12320507667229797041 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G009082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082F00AtanPositive.lo = N3.frac (1960900979046903144476884167317118580489283630266940585249568600205954794765248193232235566672032964354478190378571382445753656203123556160140965374522929884839126358583990837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aac0ba2b6c573750
  have hBridge10 : q11EdgeS005G009082F00AtanPositive.hi = N3.frac (1960900979048818928554891706001756021141995792942911934997423987431270867957979708276392628990628593369929266255324841839243844328991157888482649013473767733547445223040165323) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_500cd8cd2b305547
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1023550103841 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (1960900979046903144476884167317118580489283630266940585249568600205954794765248193232235566672032964354478190378571382445753656203123556160140965374522929884839126358583990837 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1707589615036703512037998615262262282857786650265210806780437644771941472046083013179870121849552533227386022513380525251131604390287410467182630015149550420431235604138688512 rfl
  have hInt13 : (1960900979046903144476884167317118580489283630266940585249568600205954794765248193232235566672032964354478190378571382445753656203123556160140965374522929884839126358583990837 : Int) * 1099511627776 < ((1023550103841 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 398837241144463781315488954646297771593622506363501385252060350597920625940325062887514182562166791899209558722704380443299700196989839962634277488613905579568764395861311487 rfl
  have hBridge14 : (rdn q11EdgeS005G009082F00AtanPositive.lo) = N3.frac (1023550103841) 1099511627776 := root129_rdn_cert (1023550103841 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1023550103843 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (1960900979048818928554891706001756021141995792942911934997423987431270867957979708276392628990628593369929266255324841839243844328991157888482649013473767733547445223040165323 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1707589628932948440629513341811848121456948296840782587906011361638664851995439044837838590535061900240472937252810063713853848393245691012628522383699788111087553719878811647 rfl
  have hInt17 : (1960900979048818928554891706001756021141995792942911934997423987431270867957979708276392628990628593369929266255324841839243844328991157888482649013473767733547445223040165323 : Int) * 1099511627776 ≤ (1023550103843 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 398837227248218852723974228096711932994460859787929604126486633731197245990969031229545713876657424886122643983274841980577456194031559417188385120063667888912446280121188352 rfl
  have hBridge18 : (rup q11EdgeS005G009082F00AtanPositive.hi) = N3.frac (1023550103843) 1099511627776 := root129_rup_cert (1023550103843 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G009082F00AtanValue.lo = N3.frac (1023550103841) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G009082F00AtanValue.hi = N3.frac (1023550103843) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1023550103841 : Int) * 1099511627776 = (1023550103841 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G009082F00AtanPositive.lo) = q11EdgeS005G009082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1023550103843 : Int) * 1099511627776 = (1023550103843 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G009082F00AtanPositive.hi) = q11EdgeS005G009082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G009082F00 : EV := ⟨⟨((17989704201 : Rat) / 34359738368), ((575670534437 : Rat) / 1099511627776)⟩, ⟨((712878830029 : Rat) / 1099511627776), ((356439415015 : Rat) / 549755813888)⟩, ⟨((1023550103841 : Rat) / 1099511627776), ((1023550103843 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G009082F00AtU_exact : edge q11EdgeS005G009082F00U q11EdgeS005G009082Y = q11EdgeS005G009082F00 := by
  refine q11Edge082_exact q11EdgeS005G009082F00U q11EdgeS005G009082Y q11EdgeS005G009082F00LogArgument q11EdgeS005G009082F00AtanArgument q11EdgeS005G009082F00LogValue q11EdgeS005G009082F00AtanValue q11EdgeS005G009082F00
    q11EdgeS005G009082F00LogArgument_exact q11EdgeS005G009082F00AtanArgument_exact q11EdgeS005G009082F00LogValue_exact q11EdgeS005G009082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082F00U = N3.frac (258730661011825737861) (168657192715339445000) := by simp only [q11EdgeS005G009082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (168657192715339445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 168657192715339445000 ≤ (258730661011825737861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G009082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33731438543067889 ≤ (38517847803750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G009082F00LogValue.lo = N3.frac (712878830029) (549755813888) := by simp only [q11EdgeS005G009082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G009082F00LogValue.hi = N3.frac (356439415015) (274877906944) := by simp only [q11EdgeS005G009082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (712878830029 : Int) * (1099511627776 : Int) = (712878830029 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F00LogValue.lo) = N3.frac (712878830029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (356439415015 : Int) * (549755813888 : Int) = (356439415015 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F00LogValue.hi) = N3.frac (356439415015) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G009082F00AtanValue.lo = N3.frac (1023550103841) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G009082F00AtanValue.hi = N3.frac (1023550103843) (1099511627776) := by simp only [q11EdgeS005G009082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((712878830029 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-386632797747 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F00LogValue.lo) - (1 : Rat)) = N3.frac (-386632797747) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (258730661011825737861 : Int) * (-386632797747 : Int) * (185440544498573402576330424320000 : Int) = (-100033759329932838881621053399167 : Int) * 168657192715339445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F00LogValue.lo) - (1 : Rat))) = N3.frac (-100033759329932838881621053399167) (185440544498573402576330424320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38517847803750000 : Int) * (1023550103841 : Int) * (2318006806232167532204130304 : Int) = (2464059194953759143075234375 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G009082Y * q11EdgeS005G009082F00AtanValue.lo) = N3.frac (2464059194953759143075234375) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-100033759329932838881621053399167 : Int) * 2318006806232167532204130304 + (2464059194953759143075234375 : Int) * 185440544498573402576330424320000) * (185440544498573402576330424320000 : Int) = (97090976266367892564397696600833 : Int) * 185440544498573402576330424320000 * 2318006806232167532204130304 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F00AtanValue.lo)) = N3.frac (97090976266367892564397696600833) (185440544498573402576330424320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((356439415015 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-193316398873 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F00LogValue.hi) - (1 : Rat)) = N3.frac (-193316398873) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7132328634560515483705016320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (258730661011825737861 : Int) * (-193316398873 : Int) * (7132328634560515483705016320000 : Int) = (-3847452281910542623869585679281 : Int) * 168657192715339445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F00LogValue.hi) - (1 : Rat))) = N3.frac (-3847452281910542623869585679281) (7132328634560515483705016320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (38517847803750000 : Int) * (1023550103843 : Int) * (2318006806232167532204130304 : Int) = (2464059194958573874050703125 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G009082Y * q11EdgeS005G009082F00AtanValue.hi) = N3.frac (2464059194958573874050703125) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7132328634560515483705016320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (92720272249286701288165212160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-3847452281910542623869585679281 : Int) * 2318006806232167532204130304 + (2464059194958573874050703125 : Int) * 7132328634560515483705016320000) * (92720272249286701288165212160000 : Int) = (48545488133505900851723511169347 : Int) * 7132328634560515483705016320000 * 2318006806232167532204130304 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F00AtanValue.hi)) = N3.frac (48545488133505900851723511169347) (92720272249286701288165212160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (185440544498573402576330424320000 : Nat) := by decide +kernel
  have hInt79 : (575670534432 : Int) * 185440544498573402576330424320000 ≤ (97090976266367892564397696600833 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (97090976266367892564397696600833 : Int) * 1099511627776 < ((575670534432 : Int)+1) * 185440544498573402576330424320000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F00AtanValue.lo))) = N3.frac (575670534432) 1099511627776 := root129_rdn_cert (575670534432 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (92720272249286701288165212160000 : Nat) := by decide +kernel
  have hInt83 : ((575670534437 : Int)-1) * 92720272249286701288165212160000 < (48545488133505900851723511169347 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (48545488133505900851723511169347 : Int) * 1099511627776 ≤ (575670534437 : Int) * 92720272249286701288165212160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F00AtanValue.hi))) = N3.frac (575670534437) 1099511627776 := root129_rup_cert (575670534437 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G009082F00.g.lo = N3.frac (17989704201) (34359738368) := by simp only [q11EdgeS005G009082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (575670534432 : Int) * 34359738368 = (17989704201 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F00AtanValue.lo))) = q11EdgeS005G009082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G009082F00.g.hi = N3.frac (575670534437) (1099511627776) := by simp only [q11EdgeS005G009082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (575670534437 : Int) * 1099511627776 = (575670534437 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G009082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082F00AtanValue.hi))) = q11EdgeS005G009082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G009082F00.l.lo = N3.frac (712878830029) (1099511627776) := by simp only [q11EdgeS005G009082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (712878830029 : Int) * 1099511627776 = (712878830029 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F00LogValue.lo) = q11EdgeS005G009082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G009082F00.l.hi = N3.frac (356439415015) (549755813888) := by simp only [q11EdgeS005G009082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (356439415015 : Int) * 549755813888 = (356439415015 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082F00LogValue.hi) = q11EdgeS005G009082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G009082F00.a.lo = N3.frac (1023550103841) (1099511627776) := by simp only [q11EdgeS005G009082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1023550103841 : Int) * 1099511627776 = (1023550103841 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G009082F00AtanValue.lo = q11EdgeS005G009082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G009082F00.a.hi = N3.frac (1023550103843) (1099511627776) := by simp only [q11EdgeS005G009082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1023550103843 : Int) * 1099511627776 = (1023550103843 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G009082F00AtanValue.hi = q11EdgeS005G009082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G009082F00_exact : edge (q11EdgeS005G009082X + frequencyEdge 0) q11EdgeS005G009082Y = q11EdgeS005G009082F00 := by
  rw [q11EdgeS005G009082F00U_exact]
  exact q11EdgeS005G009082F00AtU_exact

end Li2Lean.P0.Q11Data
end
