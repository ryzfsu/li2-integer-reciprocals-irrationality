/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G031.Coordinates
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

def q11EdgeS005G031082F00U : Rat := ((209206511232694095861 : Rat) / 455325664616049445000)
def q11EdgeS005G031082F00LogArgument : Rat := ((88403096562624597126086884815568257331321 : Rat) / 207321460858047141582429878684808025000000)
def q11EdgeS005G031082F00AtanArgument : Rat := ((209206511232694095861 : Rat) / 211271702365625000000)
theorem q11EdgeS005G031082F00U_exact : q11EdgeS005G031082X + frequencyEdge 0 = q11EdgeS005G031082F00U := by
  have hBridge1 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-18456321075330626639 : Int) * 2 + (1 : Int) * 455325664616049445000) * (455325664616049445000 : Int) = (209206511232694095861 : Int) * 455325664616049445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082X + frequencyEdge 0) = N3.frac (209206511232694095861) (455325664616049445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G031082F00U = N3.frac (209206511232694095861) (455325664616049445000) := by simp only [q11EdgeS005G031082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (209206511232694095861 : Int) * 455325664616049445000 = (209206511232694095861 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G031082X + frequencyEdge 0) = q11EdgeS005G031082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G031082F00LogArgument_exact : q11EdgeS005G031082F00U ^ 2 + q11EdgeS005G031082Y ^ 2 = q11EdgeS005G031082F00LogArgument := by
  have hBridge1 : q11EdgeS005G031082F00U = N3.frac (209206511232694095861) (455325664616049445000) := by simp only [q11EdgeS005G031082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (209206511232694095861 : Int) * (209206511232694095861 : Int) * (207321460858047141582429878684808025000000 : Int) = (43767364342155360904905244190568257331321 : Int) * 455325664616049445000 * 455325664616049445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F00U * q11EdgeS005G031082F00U) = N3.frac (43767364342155360904905244190568257331321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F00U ^ 2) = (q11EdgeS005G031082F00U * q11EdgeS005G031082F00U) := pow_two q11EdgeS005G031082F00U
  have hBridge8 : (q11EdgeS005G031082F00U ^ 2) = N3.frac (43767364342155360904905244190568257331321) (207321460858047141582429878684808025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42254340473125000 : Int) * (42254340473125000 : Int) * (8292858434321885663297195147392321 : Int) = (1785429288818769448847265625000000 : Int) * 91065132923209889 * 91065132923209889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G031082Y * q11EdgeS005G031082Y) = N3.frac (1785429288818769448847265625000000) (8292858434321885663297195147392321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G031082Y ^ 2) = (q11EdgeS005G031082Y * q11EdgeS005G031082Y) := pow_two q11EdgeS005G031082Y
  have hBridge16 : (q11EdgeS005G031082Y ^ 2) = N3.frac (1785429288818769448847265625000000) (8292858434321885663297195147392321) := hBridge15.trans hBridge14
  have hInt17 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8292858434321885663297195147392321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((43767364342155360904905244190568257331321 : Int) * 8292858434321885663297195147392321 + (1785429288818769448847265625000000 : Int) * 207321460858047141582429878684808025000000) * (207321460858047141582429878684808025000000 : Int) = (88403096562624597126086884815568257331321 : Int) * 207321460858047141582429878684808025000000 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G031082F00U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = N3.frac (88403096562624597126086884815568257331321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082F00LogArgument = N3.frac (88403096562624597126086884815568257331321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (88403096562624597126086884815568257331321 : Int) * 207321460858047141582429878684808025000000 = (88403096562624597126086884815568257331321 : Int) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G031082F00U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = q11EdgeS005G031082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G031082F00AtanArgument_exact : q11EdgeS005G031082F00U / q11EdgeS005G031082Y = q11EdgeS005G031082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G031082F00U = N3.frac (209206511232694095861) (455325664616049445000) := by simp only [q11EdgeS005G031082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42254340473125000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (209206511232694095861 : Int) * 91065132923209889 * (211271702365625000000 : Int) = (209206511232694095861 : Int) * 455325664616049445000 * (42254340473125000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F00U / q11EdgeS005G031082Y) = N3.frac (209206511232694095861) (211271702365625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G031082F00AtanArgument = N3.frac (209206511232694095861) (211271702365625000000) := by simp only [q11EdgeS005G031082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (209206511232694095861 : Int) * 211271702365625000000 = (209206511232694095861 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082F00U / q11EdgeS005G031082Y) = q11EdgeS005G031082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G031082F00LogK : Int := -1
def q11EdgeS005G031082F00LogDown : Rat := ((117209564557 : Rat) / 137438953472)
def q11EdgeS005G031082F00LogUp : Rat := ((937676516457 : Rat) / 1099511627776)
def q11EdgeS005G031082F00LogY : Rat := ((-20229388915 : Rat) / 254648518029)
theorem q11EdgeS005G031082F00LogK_exact : logRed q11EdgeS005G031082F00LogArgument = q11EdgeS005G031082F00LogK := by
  have hBridge1 : q11EdgeS005G031082F00LogArgument = N3.frac (88403096562624597126086884815568257331321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (207321460858047141582429878684808025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-41284424812771037410015817342574961796919 : Int) * 88403096562624597126086884815568257331321 + (17603922807367926497068638544225597381348 : Int) * 207321460858047141582429878684808025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G031082F00LogArgument.num = (88403096562624597126086884815568257331321 : Int) ∧ q11EdgeS005G031082F00LogArgument.den = (207321460858047141582429878684808025000000 : Nat) := N3.canonical hInt2 (-41284424812771037410015817342574961796919) (17603922807367926497068638544225597381348) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 88403096562624597126086884815568257331321 := by decide +kernel
  have hInt6 : (88403096562624597126086884815568257331321 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 88403096562624597126086884815568257331321 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 207321460858047141582429878684808025000000 := by decide +kernel
  have hInt9 : (207321460858047141582429878684808025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 207321460858047141582429878684808025000000 = 137 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (103660730429023570791214939342404012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88403096562624597126086884815568257331321 : Int) * 2 * (103660730429023570791214939342404012500000 : Int) = (88403096562624597126086884815568257331321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G031082F00LogArgument / pow2z (-1 : Int)) = N3.frac (88403096562624597126086884815568257331321) (103660730429023570791214939342404012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (103660730429023570791214939342404012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (88403096562624597126086884815568257331321 : Int) * 3 ≤ (4 : Int) * 103660730429023570791214939342404012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G031082F00LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (103660730429023570791214939342404012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 103660730429023570791214939342404012500000 ≤ (88403096562624597126086884815568257331321 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G031082F00LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (136 : Int) - 137 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G031082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G031082F00LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 88403096562624597126086884815568257331321 : Int) - (Nat.log2 207321460858047141582429878684808025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G031082F00LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G031082F00LogDown_exact : rdn (q11EdgeS005G031082F00LogArgument / pow2z q11EdgeS005G031082F00LogK) = q11EdgeS005G031082F00LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G031082F00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G031082F00LogK]
  have hBridge9 : pow2z q11EdgeS005G031082F00LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G031082F00LogArgument = N3.frac (88403096562624597126086884815568257331321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (103660730429023570791214939342404012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (88403096562624597126086884815568257331321 : Int) * 2 * (103660730429023570791214939342404012500000 : Int) = (88403096562624597126086884815568257331321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082F00LogArgument / pow2z q11EdgeS005G031082F00LogK) = N3.frac (88403096562624597126086884815568257331321) (103660730429023570791214939342404012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (103660730429023570791214939342404012500000 : Nat) := by decide +kernel
  have hInt18 : (937676516456 : Int) * 103660730429023570791214939342404012500000 ≤ (88403096562624597126086884815568257331321 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (88403096562624597126086884815568257331321 : Int) * 1099511627776 < ((937676516456 : Int)+1) * 103660730429023570791214939342404012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G031082F00LogArgument / pow2z q11EdgeS005G031082F00LogK)) = N3.frac (937676516456) 1099511627776 := root129_rdn_cert (937676516456 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082F00LogDown = N3.frac (117209564557) (137438953472) := by simp only [q11EdgeS005G031082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (937676516456 : Int) * 137438953472 = (117209564557 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G031082F00LogArgument / pow2z q11EdgeS005G031082F00LogK)) = q11EdgeS005G031082F00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G031082F00LogUp_exact : rup (q11EdgeS005G031082F00LogArgument / pow2z q11EdgeS005G031082F00LogK) = q11EdgeS005G031082F00LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G031082F00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G031082F00LogK]
  have hBridge16 : pow2z q11EdgeS005G031082F00LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G031082F00LogArgument = N3.frac (88403096562624597126086884815568257331321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (103660730429023570791214939342404012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (88403096562624597126086884815568257331321 : Int) * 2 * (103660730429023570791214939342404012500000 : Int) = (88403096562624597126086884815568257331321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G031082F00LogArgument / pow2z q11EdgeS005G031082F00LogK) = N3.frac (88403096562624597126086884815568257331321) (103660730429023570791214939342404012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (103660730429023570791214939342404012500000 : Nat) := by decide +kernel
  have hInt25 : ((937676516457 : Int)-1) * 103660730429023570791214939342404012500000 < (88403096562624597126086884815568257331321 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (88403096562624597126086884815568257331321 : Int) * 1099511627776 ≤ (937676516457 : Int) * 103660730429023570791214939342404012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G031082F00LogArgument / pow2z q11EdgeS005G031082F00LogK)) = N3.frac (937676516457) 1099511627776 := root129_rup_cert (937676516457 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G031082F00LogUp = N3.frac (937676516457) (1099511627776) := by simp only [q11EdgeS005G031082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (937676516457 : Int) * 1099511627776 = (937676516457 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G031082F00LogArgument / pow2z q11EdgeS005G031082F00LogK)) = q11EdgeS005G031082F00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G031082F00LogY_exact : logCoordinate q11EdgeS005G031082F00LogDown = q11EdgeS005G031082F00LogY := by
  have hBridge1 : q11EdgeS005G031082F00LogDown = N3.frac (117209564557) (137438953472) := by simp only [q11EdgeS005G031082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((117209564557 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-20229388915 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082F00LogDown - (1 : Rat)) = N3.frac (-20229388915) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((117209564557 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (254648518029 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082F00LogDown + (1 : Rat)) = N3.frac (254648518029) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-20229388915 : Int) * 137438953472 * (254648518029 : Int) = (-20229388915 : Int) * 137438953472 * (254648518029 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G031082F00LogDown - (1 : Rat)) / (q11EdgeS005G031082F00LogDown + (1 : Rat))) = N3.frac (-20229388915) (254648518029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G031082F00LogDown = ((q11EdgeS005G031082F00LogDown - (1 : Rat)) / (q11EdgeS005G031082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G031082F00LogDown = N3.frac (-20229388915) (254648518029) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G031082F00LogY = N3.frac (-20229388915) (254648518029) := by simp only [q11EdgeS005G031082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-20229388915 : Int) * 254648518029 = (-20229388915 : Int) * 254648518029 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G031082F00LogDown = q11EdgeS005G031082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G031082F00LogH0 : Rat := ((88474546099507234603842193423043517592274453165914642203873915264725891290882101956935457412412691870924242413232252 : Rat) / 88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477)
def q11EdgeS005G031082F00LogH1 : Rat := ((455561960676335043942697423371068758850829854363501062004072661278523541715501565623995323439 : Rat) / 1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997)
def q11EdgeS005G031082F00LogH2 : Rat := ((21091163079396545953045627703187761316752540430382354221190727122954592 : Rat) / 104980260938896071619199480253750258820981270448237229325118413897398585)
def q11EdgeS005G031082F00LogH3 : Rat := ((46483061149992981563736537867208858550033412391 : Rat) / 323783965291161870484630410367540254136957076637)
def q11EdgeS005G031082F00LogH4 : Rat := ((79665288740099360265364 : Rat) / 713304545078025318493251)
def q11EdgeS005G031082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082F00LogP1 : Rat := ((409228175874324877225 : Rat) / 64845867734365938044841)
def q11EdgeS005G031082F00LogP2 : Rat := ((167467699929427373492215619684511323700625 : Rat) / 4204986562222881434865330004773250053726715281)
def q11EdgeS005G031082F00LogP3 : Rat := ((68532501359988369029212504243122285938728671438046185780765625 : Rat) / 272676002438691095114803844814935737197353949216200595649658217915321)
def q11EdgeS005G031082F00LogP4 : Rat := ((28045430519652729116545131077486904587336780236806555700430762398131820844625390625 : Rat) / 17681911988475006721105658033541453007416205204801355496644579051617550316626434885638908961)
def q11EdgeS005G031082F00LogP5 : Rat := ((11476980373167605565950766630435253996170228501552934287595825848900358667032757993473649834320791015625 : Rat) / 1146598926095349702503691709566779335995664667911411245885112910005527532379078010063452324646100262148304734720201)
def q11EdgeS005G031082F00LogP6 : Rat := ((4696703742656807650557375788821049123064129997536717619228229942604032809917535711697764419985135914545782430376211181640625 : Rat) / 74352202305945072050262763769756087209122704298139941422573948904186581698345045721144145519672682624203305847177919736900707523126533041)
theorem q11EdgeS005G031082F00LogH6_exact : hsum (q11EdgeS005G031082F00LogY ^ 2) 6 0 = q11EdgeS005G031082F00LogH6 := by
  have hBridge1 : q11EdgeS005G031082F00LogY = N3.frac (-20229388915) (254648518029) := by simp only [q11EdgeS005G031082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20229388915 : Int) * (-20229388915 : Int) * (64845867734365938044841 : Int) = (409228175874324877225 : Int) * 254648518029 * 254648518029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) = N3.frac (409228175874324877225) (64845867734365938044841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F00LogY ^ 2) = (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) := pow_two q11EdgeS005G031082F00LogY
  have hBridge8 : (q11EdgeS005G031082F00LogY ^ 2) = N3.frac (409228175874324877225) (64845867734365938044841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G031082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G031082F00LogH5_exact : hsum (q11EdgeS005G031082F00LogY ^ 2) 5 1 = q11EdgeS005G031082F00LogH5 := by
  have hBridge1 : q11EdgeS005G031082F00LogY = N3.frac (-20229388915) (254648518029) := by simp only [q11EdgeS005G031082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20229388915 : Int) * (-20229388915 : Int) * (64845867734365938044841 : Int) = (409228175874324877225 : Int) * 254648518029 * 254648518029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) = N3.frac (409228175874324877225) (64845867734365938044841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F00LogY ^ 2) = (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) := pow_two q11EdgeS005G031082F00LogY
  have hBridge8 : (q11EdgeS005G031082F00LogY ^ 2) = N3.frac (409228175874324877225) (64845867734365938044841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (409228175874324877225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 64845867734365938044841 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH6)) = q11EdgeS005G031082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F00LogY ^ 2) 5 0 q11EdgeS005G031082F00LogH6 q11EdgeS005G031082F00LogH5 q11EdgeS005G031082F00LogH6_exact hBridge32
theorem q11EdgeS005G031082F00LogH4_exact : hsum (q11EdgeS005G031082F00LogY ^ 2) 4 2 = q11EdgeS005G031082F00LogH4 := by
  have hBridge1 : q11EdgeS005G031082F00LogY = N3.frac (-20229388915) (254648518029) := by simp only [q11EdgeS005G031082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20229388915 : Int) * (-20229388915 : Int) * (64845867734365938044841 : Int) = (409228175874324877225 : Int) * 254648518029 * 254648518029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) = N3.frac (409228175874324877225) (64845867734365938044841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F00LogY ^ 2) = (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) := pow_two q11EdgeS005G031082F00LogY
  have hBridge8 : (q11EdgeS005G031082F00LogY ^ 2) = N3.frac (409228175874324877225) (64845867734365938044841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F00LogH4 = N3.frac (79665288740099360265364) (713304545078025318493251) := by simp only [q11EdgeS005G031082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (713304545078025318493251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (409228175874324877225 : Int) * (1 : Int) * (713304545078025318493251 : Int) = (409228175874324877225 : Int) * 64845867734365938044841 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH5) = N3.frac (409228175874324877225) (713304545078025318493251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (713304545078025318493251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (713304545078025318493251 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 713304545078025318493251 + (409228175874324877225 : Int) * 9) * (713304545078025318493251 : Int) = (79665288740099360265364 : Int) * 9 * 713304545078025318493251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH5)) = N3.frac (79665288740099360265364) (713304545078025318493251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (713304545078025318493251 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (713304545078025318493251 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (79665288740099360265364 : Int) * 713304545078025318493251 = (79665288740099360265364 : Int) * 713304545078025318493251 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH5)) = q11EdgeS005G031082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F00LogY ^ 2) 4 1 q11EdgeS005G031082F00LogH5 q11EdgeS005G031082F00LogH4 q11EdgeS005G031082F00LogH5_exact hBridge32
theorem q11EdgeS005G031082F00LogH3_exact : hsum (q11EdgeS005G031082F00LogY ^ 2) 3 3 = q11EdgeS005G031082F00LogH3 := by
  have hBridge1 : q11EdgeS005G031082F00LogY = N3.frac (-20229388915) (254648518029) := by simp only [q11EdgeS005G031082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20229388915 : Int) * (-20229388915 : Int) * (64845867734365938044841 : Int) = (409228175874324877225 : Int) * 254648518029 * 254648518029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) = N3.frac (409228175874324877225) (64845867734365938044841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F00LogY ^ 2) = (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) := pow_two q11EdgeS005G031082F00LogY
  have hBridge8 : (q11EdgeS005G031082F00LogY ^ 2) = N3.frac (409228175874324877225) (64845867734365938044841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F00LogH3 = N3.frac (46483061149992981563736537867208858550033412391) (323783965291161870484630410367540254136957076637) := by simp only [q11EdgeS005G031082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F00LogH4 = N3.frac (79665288740099360265364) (713304545078025318493251) := by simp only [q11EdgeS005G031082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (713304545078025318493251 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (46254852184451695783518630052505750590993868091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (409228175874324877225 : Int) * (79665288740099360265364 : Int) * (46254852184451695783518630052505750590993868091 : Int) = (32601280791612254316843973529015422719934900 : Int) * 64845867734365938044841 * 713304545078025318493251 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH4) = N3.frac (32601280791612254316843973529015422719934900) (46254852184451695783518630052505750590993868091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (46254852184451695783518630052505750590993868091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (323783965291161870484630410367540254136957076637 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 46254852184451695783518630052505750590993868091 + (32601280791612254316843973529015422719934900 : Int) * 7) * (323783965291161870484630410367540254136957076637 : Int) = (46483061149992981563736537867208858550033412391 : Int) * 7 * 46254852184451695783518630052505750590993868091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH4)) = N3.frac (46483061149992981563736537867208858550033412391) (323783965291161870484630410367540254136957076637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (323783965291161870484630410367540254136957076637 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (323783965291161870484630410367540254136957076637 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (46483061149992981563736537867208858550033412391 : Int) * 323783965291161870484630410367540254136957076637 = (46483061149992981563736537867208858550033412391 : Int) * 323783965291161870484630410367540254136957076637 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH4)) = q11EdgeS005G031082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F00LogY ^ 2) 3 2 q11EdgeS005G031082F00LogH4 q11EdgeS005G031082F00LogH3 q11EdgeS005G031082F00LogH4_exact hBridge32
theorem q11EdgeS005G031082F00LogH2_exact : hsum (q11EdgeS005G031082F00LogY ^ 2) 2 4 = q11EdgeS005G031082F00LogH2 := by
  have hBridge1 : q11EdgeS005G031082F00LogY = N3.frac (-20229388915) (254648518029) := by simp only [q11EdgeS005G031082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20229388915 : Int) * (-20229388915 : Int) * (64845867734365938044841 : Int) = (409228175874324877225 : Int) * 254648518029 * 254648518029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) = N3.frac (409228175874324877225) (64845867734365938044841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F00LogY ^ 2) = (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) := pow_two q11EdgeS005G031082F00LogY
  have hBridge8 : (q11EdgeS005G031082F00LogY ^ 2) = N3.frac (409228175874324877225) (64845867734365938044841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F00LogH2 = N3.frac (21091163079396545953045627703187761316752540430382354221190727122954592) (104980260938896071619199480253750258820981270448237229325118413897398585) := by simp only [q11EdgeS005G031082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F00LogH3 = N3.frac (46483061149992981563736537867208858550033412391) (323783965291161870484630410367540254136957076637) := by simp only [q11EdgeS005G031082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (323783965291161870484630410367540254136957076637 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20996052187779214323839896050750051764196254089647445865023682779479717 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (409228175874324877225 : Int) * (46483061149992981563736537867208858550033412391 : Int) * (20996052187779214323839896050750051764196254089647445865023682779479717 : Int) = (19022178323466325841146330487541910511257268146981671233408868694975 : Int) * 64845867734365938044841 * 323783965291161870484630410367540254136957076637 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH3) = N3.frac (19022178323466325841146330487541910511257268146981671233408868694975) (20996052187779214323839896050750051764196254089647445865023682779479717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20996052187779214323839896050750051764196254089647445865023682779479717 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (104980260938896071619199480253750258820981270448237229325118413897398585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20996052187779214323839896050750051764196254089647445865023682779479717 + (19022178323466325841146330487541910511257268146981671233408868694975 : Int) * 5) * (104980260938896071619199480253750258820981270448237229325118413897398585 : Int) = (21091163079396545953045627703187761316752540430382354221190727122954592 : Int) * 5 * 20996052187779214323839896050750051764196254089647445865023682779479717 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH3)) = N3.frac (21091163079396545953045627703187761316752540430382354221190727122954592) (104980260938896071619199480253750258820981270448237229325118413897398585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104980260938896071619199480253750258820981270448237229325118413897398585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (104980260938896071619199480253750258820981270448237229325118413897398585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21091163079396545953045627703187761316752540430382354221190727122954592 : Int) * 104980260938896071619199480253750258820981270448237229325118413897398585 = (21091163079396545953045627703187761316752540430382354221190727122954592 : Int) * 104980260938896071619199480253750258820981270448237229325118413897398585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH3)) = q11EdgeS005G031082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F00LogY ^ 2) 2 3 q11EdgeS005G031082F00LogH3 q11EdgeS005G031082F00LogH2 q11EdgeS005G031082F00LogH3_exact hBridge32
theorem q11EdgeS005G031082F00LogH1_exact : hsum (q11EdgeS005G031082F00LogY ^ 2) 1 5 = q11EdgeS005G031082F00LogH1 := by
  have hBridge1 : q11EdgeS005G031082F00LogY = N3.frac (-20229388915) (254648518029) := by simp only [q11EdgeS005G031082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20229388915 : Int) * (-20229388915 : Int) * (64845867734365938044841 : Int) = (409228175874324877225 : Int) * 254648518029 * 254648518029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) = N3.frac (409228175874324877225) (64845867734365938044841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F00LogY ^ 2) = (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) := pow_two q11EdgeS005G031082F00LogY
  have hBridge8 : (q11EdgeS005G031082F00LogY ^ 2) = N3.frac (409228175874324877225) (64845867734365938044841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F00LogH1 = N3.frac (455561960676335043942697423371068758850829854363501062004072661278523541715501565623995323439) (1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997) := by simp only [q11EdgeS005G031082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F00LogH2 = N3.frac (21091163079396545953045627703187761316752540430382354221190727122954592) (104980260938896071619199480253750258820981270448237229325118413897398585) := by simp only [q11EdgeS005G031082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (104980260938896071619199480253750258820981270448237229325118413897398585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (409228175874324877225 : Int) * (21091163079396545953045627703187761316752540430382354221190727122954592 : Int) * (1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997 : Int) = (1726219638809871434318867176838131660480587440266270923528465620339750255423070225929993440 : Int) * 64845867734365938044841 * 104980260938896071619199480253750258820981270448237229325118413897398585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH2) = N3.frac (1726219638809871434318867176838131660480587440266270923528465620339750255423070225929993440) (1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997 + (1726219638809871434318867176838131660480587440266270923528465620339750255423070225929993440 : Int) * 3) * (1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997 : Int) = (455561960676335043942697423371068758850829854363501062004072661278523541715501565623995323439 : Int) * 3 * 1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH2)) = N3.frac (455561960676335043942697423371068758850829854363501062004072661278523541715501565623995323439) (1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (455561960676335043942697423371068758850829854363501062004072661278523541715501565623995323439 : Int) * 1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997 = (455561960676335043942697423371068758850829854363501062004072661278523541715501565623995323439 : Int) * 1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH2)) = q11EdgeS005G031082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F00LogY ^ 2) 1 4 q11EdgeS005G031082F00LogH2 q11EdgeS005G031082F00LogH1 q11EdgeS005G031082F00LogH2_exact hBridge32
theorem q11EdgeS005G031082F00LogH0_exact : hsum (q11EdgeS005G031082F00LogY ^ 2) 0 6 = q11EdgeS005G031082F00LogH0 := by
  have hBridge1 : q11EdgeS005G031082F00LogY = N3.frac (-20229388915) (254648518029) := by simp only [q11EdgeS005G031082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-20229388915 : Int) * (-20229388915 : Int) * (64845867734365938044841 : Int) = (409228175874324877225 : Int) * 254648518029 * 254648518029 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) = N3.frac (409228175874324877225) (64845867734365938044841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F00LogY ^ 2) = (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) := pow_two q11EdgeS005G031082F00LogY
  have hBridge8 : (q11EdgeS005G031082F00LogY ^ 2) = N3.frac (409228175874324877225) (64845867734365938044841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F00LogH0 = N3.frac (88474546099507234603842193423043517592274453165914642203873915264725891290882101956935457412412691870924242413232252) (88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477) := by simp only [q11EdgeS005G031082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F00LogH1 = N3.frac (455561960676335043942697423371068758850829854363501062004072661278523541715501565623995323439) (1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997) := by simp only [q11EdgeS005G031082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (409228175874324877225 : Int) * (455561960676335043942697423371068758850829854363501062004072661278523541715501565623995323439 : Int) * (88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477 : Int) = (186428790165307511057931786401508720608273736735976270720221194300271297693095182049628414662971685504777839776775 : Int) * 64845867734365938044841 * 1361507223112575517525135668582691881571047800769704373241632586974551374380235486194195989997 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH1) = N3.frac (186428790165307511057931786401508720608273736735976270720221194300271297693095182049628414662971685504777839776775) (88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477 + (186428790165307511057931786401508720608273736735976270720221194300271297693095182049628414662971685504777839776775 : Int) * 1) * (88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477 : Int) = (88474546099507234603842193423043517592274453165914642203873915264725891290882101956935457412412691870924242413232252 : Int) * 1 * 88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH1)) = N3.frac (88474546099507234603842193423043517592274453165914642203873915264725891290882101956935457412412691870924242413232252) (88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (88474546099507234603842193423043517592274453165914642203873915264725891290882101956935457412412691870924242413232252 : Int) * 88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477 = (88474546099507234603842193423043517592274453165914642203873915264725891290882101956935457412412691870924242413232252 : Int) * 88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082F00LogY ^ 2) * q11EdgeS005G031082F00LogH1)) = q11EdgeS005G031082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F00LogY ^ 2) 0 5 q11EdgeS005G031082F00LogH1 q11EdgeS005G031082F00LogH0 q11EdgeS005G031082F00LogH1_exact hBridge32
theorem q11EdgeS005G031082F00LogP0_exact : (q11EdgeS005G031082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G031082F00LogP0 := by
  have hBridge1 : q11EdgeS005G031082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G031082F00LogP1_exact : (q11EdgeS005G031082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G031082F00LogP1 := by
  have hBridge1 : q11EdgeS005G031082F00LogP1 = N3.frac (409228175874324877225) (64845867734365938044841) := by simp only [q11EdgeS005G031082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F00LogY = N3.frac (-20229388915) (254648518029) := by simp only [q11EdgeS005G031082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20229388915 : Int) * (-20229388915 : Int) * (64845867734365938044841 : Int) = (409228175874324877225 : Int) * 254648518029 * 254648518029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) = N3.frac (409228175874324877225) (64845867734365938044841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F00LogY ^ 2) = (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) := pow_two q11EdgeS005G031082F00LogY
  have hBridge10 : (q11EdgeS005G031082F00LogY ^ 2) = N3.frac (409228175874324877225) (64845867734365938044841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (409228175874324877225 : Int) * (64845867734365938044841 : Int) = (409228175874324877225 : Int) * 1 * 64845867734365938044841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F00LogP0 * (q11EdgeS005G031082F00LogY ^ 2)) = N3.frac (409228175874324877225) (64845867734365938044841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (409228175874324877225 : Int) * 64845867734365938044841 = (409228175874324877225 : Int) * 64845867734365938044841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F00LogP0 * (q11EdgeS005G031082F00LogY ^ 2)) = q11EdgeS005G031082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F00LogY ^ 2) 0 q11EdgeS005G031082F00LogP0 q11EdgeS005G031082F00LogP1 q11EdgeS005G031082F00LogP0_exact hBridge19
theorem q11EdgeS005G031082F00LogP2_exact : (q11EdgeS005G031082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G031082F00LogP2 := by
  have hBridge1 : q11EdgeS005G031082F00LogP2 = N3.frac (167467699929427373492215619684511323700625) (4204986562222881434865330004773250053726715281) := by simp only [q11EdgeS005G031082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F00LogP1 = N3.frac (409228175874324877225) (64845867734365938044841) := by simp only [q11EdgeS005G031082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F00LogY = N3.frac (-20229388915) (254648518029) := by simp only [q11EdgeS005G031082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20229388915 : Int) * (-20229388915 : Int) * (64845867734365938044841 : Int) = (409228175874324877225 : Int) * 254648518029 * 254648518029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) = N3.frac (409228175874324877225) (64845867734365938044841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F00LogY ^ 2) = (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) := pow_two q11EdgeS005G031082F00LogY
  have hBridge10 : (q11EdgeS005G031082F00LogY ^ 2) = N3.frac (409228175874324877225) (64845867734365938044841) := hBridge9.trans hBridge8
  have hInt11 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4204986562222881434865330004773250053726715281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (409228175874324877225 : Int) * (409228175874324877225 : Int) * (4204986562222881434865330004773250053726715281 : Int) = (167467699929427373492215619684511323700625 : Int) * 64845867734365938044841 * 64845867734365938044841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F00LogP1 * (q11EdgeS005G031082F00LogY ^ 2)) = N3.frac (167467699929427373492215619684511323700625) (4204986562222881434865330004773250053726715281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4204986562222881434865330004773250053726715281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4204986562222881434865330004773250053726715281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (167467699929427373492215619684511323700625 : Int) * 4204986562222881434865330004773250053726715281 = (167467699929427373492215619684511323700625 : Int) * 4204986562222881434865330004773250053726715281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F00LogP1 * (q11EdgeS005G031082F00LogY ^ 2)) = q11EdgeS005G031082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F00LogY ^ 2) 1 q11EdgeS005G031082F00LogP1 q11EdgeS005G031082F00LogP2 q11EdgeS005G031082F00LogP1_exact hBridge19
theorem q11EdgeS005G031082F00LogP3_exact : (q11EdgeS005G031082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G031082F00LogP3 := by
  have hBridge1 : q11EdgeS005G031082F00LogP3 = N3.frac (68532501359988369029212504243122285938728671438046185780765625) (272676002438691095114803844814935737197353949216200595649658217915321) := by simp only [q11EdgeS005G031082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F00LogP2 = N3.frac (167467699929427373492215619684511323700625) (4204986562222881434865330004773250053726715281) := by simp only [q11EdgeS005G031082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F00LogY = N3.frac (-20229388915) (254648518029) := by simp only [q11EdgeS005G031082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20229388915 : Int) * (-20229388915 : Int) * (64845867734365938044841 : Int) = (409228175874324877225 : Int) * 254648518029 * 254648518029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) = N3.frac (409228175874324877225) (64845867734365938044841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F00LogY ^ 2) = (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) := pow_two q11EdgeS005G031082F00LogY
  have hBridge10 : (q11EdgeS005G031082F00LogY ^ 2) = N3.frac (409228175874324877225) (64845867734365938044841) := hBridge9.trans hBridge8
  have hInt11 : (4204986562222881434865330004773250053726715281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (272676002438691095114803844814935737197353949216200595649658217915321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (167467699929427373492215619684511323700625 : Int) * (409228175874324877225 : Int) * (272676002438691095114803844814935737197353949216200595649658217915321 : Int) = (68532501359988369029212504243122285938728671438046185780765625 : Int) * 4204986562222881434865330004773250053726715281 * 64845867734365938044841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F00LogP2 * (q11EdgeS005G031082F00LogY ^ 2)) = N3.frac (68532501359988369029212504243122285938728671438046185780765625) (272676002438691095114803844814935737197353949216200595649658217915321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (272676002438691095114803844814935737197353949216200595649658217915321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (272676002438691095114803844814935737197353949216200595649658217915321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68532501359988369029212504243122285938728671438046185780765625 : Int) * 272676002438691095114803844814935737197353949216200595649658217915321 = (68532501359988369029212504243122285938728671438046185780765625 : Int) * 272676002438691095114803844814935737197353949216200595649658217915321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F00LogP2 * (q11EdgeS005G031082F00LogY ^ 2)) = q11EdgeS005G031082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F00LogY ^ 2) 2 q11EdgeS005G031082F00LogP2 q11EdgeS005G031082F00LogP3 q11EdgeS005G031082F00LogP2_exact hBridge19
theorem q11EdgeS005G031082F00LogP4_exact : (q11EdgeS005G031082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G031082F00LogP4 := by
  have hBridge1 : q11EdgeS005G031082F00LogP4 = N3.frac (28045430519652729116545131077486904587336780236806555700430762398131820844625390625) (17681911988475006721105658033541453007416205204801355496644579051617550316626434885638908961) := by simp only [q11EdgeS005G031082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F00LogP3 = N3.frac (68532501359988369029212504243122285938728671438046185780765625) (272676002438691095114803844814935737197353949216200595649658217915321) := by simp only [q11EdgeS005G031082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F00LogY = N3.frac (-20229388915) (254648518029) := by simp only [q11EdgeS005G031082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20229388915 : Int) * (-20229388915 : Int) * (64845867734365938044841 : Int) = (409228175874324877225 : Int) * 254648518029 * 254648518029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) = N3.frac (409228175874324877225) (64845867734365938044841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F00LogY ^ 2) = (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) := pow_two q11EdgeS005G031082F00LogY
  have hBridge10 : (q11EdgeS005G031082F00LogY ^ 2) = N3.frac (409228175874324877225) (64845867734365938044841) := hBridge9.trans hBridge8
  have hInt11 : (272676002438691095114803844814935737197353949216200595649658217915321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17681911988475006721105658033541453007416205204801355496644579051617550316626434885638908961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (68532501359988369029212504243122285938728671438046185780765625 : Int) * (409228175874324877225 : Int) * (17681911988475006721105658033541453007416205204801355496644579051617550316626434885638908961 : Int) = (28045430519652729116545131077486904587336780236806555700430762398131820844625390625 : Int) * 272676002438691095114803844814935737197353949216200595649658217915321 * 64845867734365938044841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F00LogP3 * (q11EdgeS005G031082F00LogY ^ 2)) = N3.frac (28045430519652729116545131077486904587336780236806555700430762398131820844625390625) (17681911988475006721105658033541453007416205204801355496644579051617550316626434885638908961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17681911988475006721105658033541453007416205204801355496644579051617550316626434885638908961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17681911988475006721105658033541453007416205204801355496644579051617550316626434885638908961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (28045430519652729116545131077486904587336780236806555700430762398131820844625390625 : Int) * 17681911988475006721105658033541453007416205204801355496644579051617550316626434885638908961 = (28045430519652729116545131077486904587336780236806555700430762398131820844625390625 : Int) * 17681911988475006721105658033541453007416205204801355496644579051617550316626434885638908961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F00LogP3 * (q11EdgeS005G031082F00LogY ^ 2)) = q11EdgeS005G031082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F00LogY ^ 2) 3 q11EdgeS005G031082F00LogP3 q11EdgeS005G031082F00LogP4 q11EdgeS005G031082F00LogP3_exact hBridge19
theorem q11EdgeS005G031082F00LogP5_exact : (q11EdgeS005G031082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G031082F00LogP5 := by
  have hBridge1 : q11EdgeS005G031082F00LogP5 = N3.frac (11476980373167605565950766630435253996170228501552934287595825848900358667032757993473649834320791015625) (1146598926095349702503691709566779335995664667911411245885112910005527532379078010063452324646100262148304734720201) := by simp only [q11EdgeS005G031082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F00LogP4 = N3.frac (28045430519652729116545131077486904587336780236806555700430762398131820844625390625) (17681911988475006721105658033541453007416205204801355496644579051617550316626434885638908961) := by simp only [q11EdgeS005G031082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F00LogY = N3.frac (-20229388915) (254648518029) := by simp only [q11EdgeS005G031082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20229388915 : Int) * (-20229388915 : Int) * (64845867734365938044841 : Int) = (409228175874324877225 : Int) * 254648518029 * 254648518029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) = N3.frac (409228175874324877225) (64845867734365938044841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F00LogY ^ 2) = (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) := pow_two q11EdgeS005G031082F00LogY
  have hBridge10 : (q11EdgeS005G031082F00LogY ^ 2) = N3.frac (409228175874324877225) (64845867734365938044841) := hBridge9.trans hBridge8
  have hInt11 : (17681911988475006721105658033541453007416205204801355496644579051617550316626434885638908961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1146598926095349702503691709566779335995664667911411245885112910005527532379078010063452324646100262148304734720201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28045430519652729116545131077486904587336780236806555700430762398131820844625390625 : Int) * (409228175874324877225 : Int) * (1146598926095349702503691709566779335995664667911411245885112910005527532379078010063452324646100262148304734720201 : Int) = (11476980373167605565950766630435253996170228501552934287595825848900358667032757993473649834320791015625 : Int) * 17681911988475006721105658033541453007416205204801355496644579051617550316626434885638908961 * 64845867734365938044841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F00LogP4 * (q11EdgeS005G031082F00LogY ^ 2)) = N3.frac (11476980373167605565950766630435253996170228501552934287595825848900358667032757993473649834320791015625) (1146598926095349702503691709566779335995664667911411245885112910005527532379078010063452324646100262148304734720201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1146598926095349702503691709566779335995664667911411245885112910005527532379078010063452324646100262148304734720201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1146598926095349702503691709566779335995664667911411245885112910005527532379078010063452324646100262148304734720201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11476980373167605565950766630435253996170228501552934287595825848900358667032757993473649834320791015625 : Int) * 1146598926095349702503691709566779335995664667911411245885112910005527532379078010063452324646100262148304734720201 = (11476980373167605565950766630435253996170228501552934287595825848900358667032757993473649834320791015625 : Int) * 1146598926095349702503691709566779335995664667911411245885112910005527532379078010063452324646100262148304734720201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F00LogP4 * (q11EdgeS005G031082F00LogY ^ 2)) = q11EdgeS005G031082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F00LogY ^ 2) 4 q11EdgeS005G031082F00LogP4 q11EdgeS005G031082F00LogP5 q11EdgeS005G031082F00LogP4_exact hBridge19
theorem q11EdgeS005G031082F00LogP6_exact : (q11EdgeS005G031082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G031082F00LogP6 := by
  have hBridge1 : q11EdgeS005G031082F00LogP6 = N3.frac (4696703742656807650557375788821049123064129997536717619228229942604032809917535711697764419985135914545782430376211181640625) (74352202305945072050262763769756087209122704298139941422573948904186581698345045721144145519672682624203305847177919736900707523126533041) := by simp only [q11EdgeS005G031082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F00LogP5 = N3.frac (11476980373167605565950766630435253996170228501552934287595825848900358667032757993473649834320791015625) (1146598926095349702503691709566779335995664667911411245885112910005527532379078010063452324646100262148304734720201) := by simp only [q11EdgeS005G031082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F00LogY = N3.frac (-20229388915) (254648518029) := by simp only [q11EdgeS005G031082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-20229388915 : Int) * (-20229388915 : Int) * (64845867734365938044841 : Int) = (409228175874324877225 : Int) * 254648518029 * 254648518029 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) = N3.frac (409228175874324877225) (64845867734365938044841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F00LogY ^ 2) = (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) := pow_two q11EdgeS005G031082F00LogY
  have hBridge10 : (q11EdgeS005G031082F00LogY ^ 2) = N3.frac (409228175874324877225) (64845867734365938044841) := hBridge9.trans hBridge8
  have hInt11 : (1146598926095349702503691709566779335995664667911411245885112910005527532379078010063452324646100262148304734720201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (74352202305945072050262763769756087209122704298139941422573948904186581698345045721144145519672682624203305847177919736900707523126533041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11476980373167605565950766630435253996170228501552934287595825848900358667032757993473649834320791015625 : Int) * (409228175874324877225 : Int) * (74352202305945072050262763769756087209122704298139941422573948904186581698345045721144145519672682624203305847177919736900707523126533041 : Int) = (4696703742656807650557375788821049123064129997536717619228229942604032809917535711697764419985135914545782430376211181640625 : Int) * 1146598926095349702503691709566779335995664667911411245885112910005527532379078010063452324646100262148304734720201 * 64845867734365938044841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F00LogP5 * (q11EdgeS005G031082F00LogY ^ 2)) = N3.frac (4696703742656807650557375788821049123064129997536717619228229942604032809917535711697764419985135914545782430376211181640625) (74352202305945072050262763769756087209122704298139941422573948904186581698345045721144145519672682624203305847177919736900707523126533041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74352202305945072050262763769756087209122704298139941422573948904186581698345045721144145519672682624203305847177919736900707523126533041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (74352202305945072050262763769756087209122704298139941422573948904186581698345045721144145519672682624203305847177919736900707523126533041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4696703742656807650557375788821049123064129997536717619228229942604032809917535711697764419985135914545782430376211181640625 : Int) * 74352202305945072050262763769756087209122704298139941422573948904186581698345045721144145519672682624203305847177919736900707523126533041 = (4696703742656807650557375788821049123064129997536717619228229942604032809917535711697764419985135914545782430376211181640625 : Int) * 74352202305945072050262763769756087209122704298139941422573948904186581698345045721144145519672682624203305847177919736900707523126533041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F00LogP5 * (q11EdgeS005G031082F00LogY ^ 2)) = q11EdgeS005G031082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F00LogY ^ 2) 5 q11EdgeS005G031082F00LogP5 q11EdgeS005G031082F00LogP6 q11EdgeS005G031082F00LogP5_exact hBridge19
def q11EdgeS005G031082F00LogPositive : QI := ⟨((-937183625159 : Rat) / 1099511627776), ((-937183625157 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G031082F00LogPositive_exact : logPos q11EdgeS005G031082F00LogArgument q11EdgeS005G031082F00LogK = q11EdgeS005G031082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G031082F00LogArgument q11EdgeS005G031082F00LogK q11EdgeS005G031082F00LogDown q11EdgeS005G031082F00LogUp q11EdgeS005G031082F00LogY q11EdgeS005G031082F00LogH0 q11EdgeS005G031082F00LogP6 q11EdgeS005G031082F00LogPositive
    q11EdgeS005G031082F00LogDown_exact q11EdgeS005G031082F00LogUp_exact q11EdgeS005G031082F00LogY_exact q11EdgeS005G031082F00LogH0_exact q11EdgeS005G031082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F00LogDown = N3.frac (117209564557) (137438953472) := by simp only [q11EdgeS005G031082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082F00LogUp = N3.frac (937676516457) (1099511627776) := by simp only [q11EdgeS005G031082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082F00LogY = N3.frac (-20229388915) (254648518029) := by simp only [q11EdgeS005G031082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G031082F00LogH0 = N3.frac (88474546099507234603842193423043517592274453165914642203873915264725891290882101956935457412412691870924242413232252) (88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477) := by simp only [q11EdgeS005G031082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082F00LogP6 = N3.frac (4696703742656807650557375788821049123064129997536717619228229942604032809917535711697764419985135914545782430376211181640625) (74352202305945072050262763769756087209122704298139941422573948904186581698345045721144145519672682624203305847177919736900707523126533041) := by simp only [q11EdgeS005G031082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (117209564557 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G031082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (254648518029 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-20229388915 : Int) * 1 < (0 : Int) * 254648518029 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G031082F00LogY) = N3.frac (20229388915) (254648518029) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-20229388915) (254648518029))
  have hInt18 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22482438232394424691412476605185885643175263039640752440540856573320728888539093648919117169950080621066493747361103829663294833 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-20229388915 : Int) * (88474546099507234603842193423043517592274453165914642203873915264725891290882101956935457412412691870924242413232252 : Int) * (22482438232394424691412476605185885643175263039640752440540856573320728888539093648919117169950080621066493747361103829663294833 : Int) = (-1789786002125028138657269684041402440343764312512240318835238151513895235793265433899529949549115892338985480279013367929286580 : Int) * 254648518029 * 88288117309341927092784261636642008871666179429178665933153694070425619993189006774885828997749720185419464573455477 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogH0) = N3.frac (-1789786002125028138657269684041402440343764312512240318835238151513895235793265433899529949549115892338985480279013367929286580) (22482438232394424691412476605185885643175263039640752440540856573320728888539093648919117169950080621066493747361103829663294833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (22482438232394424691412476605185885643175263039640752440540856573320728888539093648919117169950080621066493747361103829663294833 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (22482438232394424691412476605185885643175263039640752440540856573320728888539093648919117169950080621066493747361103829663294833 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1789786002125028138657269684041402440343764312512240318835238151513895235793265433899529949549115892338985480279013367929286580 : Int) * (22482438232394424691412476605185885643175263039640752440540856573320728888539093648919117169950080621066493747361103829663294833 : Int) = (-3579572004250056277314539368082804880687528625024480637670476303027790471586530867799059899098231784677970960558026735858573160 : Int) * 1 * 22482438232394424691412476605185885643175263039640752440540856573320728888539093648919117169950080621066493747361103829663294833 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogH0)) = N3.frac (-3579572004250056277314539368082804880687528625024480637670476303027790471586530867799059899098231784677970960558026735858573160) (22482438232394424691412476605185885643175263039640752440540856573320728888539093648919117169950080621066493747361103829663294833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (74352202305945072050262763769756087209122704298139941422573948904186581698345045721144145519672682624203305847177919736900707523126533041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18933678129401309053875041394010100978604779258738124664511326135113481543190899814783604246874168695408230560786487612892874756285742883539352696189 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20229388915 : Int) * (4696703742656807650557375788821049123064129997536717619228229942604032809917535711697764419985135914545782430376211181640625 : Int) * (18933678129401309053875041394010100978604779258738124664511326135113481543190899814783604246874168695408230560786487612892874756285742883539352696189 : Int) = (95011446628740637335472571353865912048783982206288252711900745655985107559242098990335391387928712934480838357054285757579910888671875 : Int) * 254648518029 * 74352202305945072050262763769756087209122704298139941422573948904186581698345045721144145519672682624203305847177919736900707523126533041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G031082F00LogY) * q11EdgeS005G031082F00LogP6) = N3.frac (95011446628740637335472571353865912048783982206288252711900745655985107559242098990335391387928712934480838357054285757579910888671875) (18933678129401309053875041394010100978604779258738124664511326135113481543190899814783604246874168695408230560786487612892874756285742883539352696189) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (254648518029 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-20229388915 : Int) * (-20229388915 : Int) * (64845867734365938044841 : Int) = (409228175874324877225 : Int) * 254648518029 * 254648518029 := by decide +kernel
  have hBridge37 : (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) = N3.frac (409228175874324877225) (64845867734365938044841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G031082F00LogY ^ 2) = (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogY) := pow_two q11EdgeS005G031082F00LogY
  have hBridge39 : (q11EdgeS005G031082F00LogY ^ 2) = N3.frac (409228175874324877225) (64845867734365938044841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 64845867734365938044841 - (409228175874324877225 : Int) * 1) * (64845867734365938044841 : Int) = (64436639558491613167616 : Int) * 1 * 64845867734365938044841 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G031082F00LogY ^ 2)) = N3.frac (64436639558491613167616) (64845867734365938044841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18933678129401309053875041394010100978604779258738124664511326135113481543190899814783604246874168695408230560786487612892874756285742883539352696189 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (64845867734365938044841 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (18814191802296764231227008051679397892407666942346835836028724681423620515803995760158659898740742452457140931068639437822467635732413567397122801664 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (64436639558491613167616 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (95011446628740637335472571353865912048783982206288252711900745655985107559242098990335391387928712934480838357054285757579910888671875 : Int) * 64845867734365938044841 * (18814191802296764231227008051679397892407666942346835836028724681423620515803995760158659898740742452457140931068639437822467635732413567397122801664 : Int) = (95011446628740637335472571353865912048783982206288252711900745655985107559242098990335391387928712934480838357054285757579910888671875 : Int) * 18933678129401309053875041394010100978604779258738124664511326135113481543190899814783604246874168695408230560786487612892874756285742883539352696189 * (64436639558491613167616 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G031082F00LogY) * q11EdgeS005G031082F00LogP6) / ((1 : Rat) - (q11EdgeS005G031082F00LogY ^ 2))) = N3.frac (95011446628740637335472571353865912048783982206288252711900745655985107559242098990335391387928712934480838357054285757579910888671875) (18814191802296764231227008051679397892407666942346835836028724681423620515803995760158659898740742452457140931068639437822467635732413567397122801664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (18814191802296764231227008051679397892407666942346835836028724681423620515803995760158659898740742452457140931068639437822467635732413567397122801664 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (9407095901148382115613504025839698946203833471173417918014362340711810257901997880079329949370371226228570465534319718911233817866206783698561400832 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (95011446628740637335472571353865912048783982206288252711900745655985107559242098990335391387928712934480838357054285757579910888671875 : Int) * (9407095901148382115613504025839698946203833471173417918014362340711810257901997880079329949370371226228570465534319718911233817866206783698561400832 : Int) = (95011446628740637335472571353865912048783982206288252711900745655985107559242098990335391387928712934480838357054285757579910888671875 : Int) * 1 * 18814191802296764231227008051679397892407666942346835836028724681423620515803995760158659898740742452457140931068639437822467635732413567397122801664 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G031082F00LogY) * q11EdgeS005G031082F00LogP6) / ((1 : Rat) - (q11EdgeS005G031082F00LogY ^ 2)))) = N3.frac (95011446628740637335472571353865912048783982206288252711900745655985107559242098990335391387928712934480838357054285757579910888671875) (9407095901148382115613504025839698946203833471173417918014362340711810257901997880079329949370371226228570465534319718911233817866206783698561400832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge61 : (q11EdgeS005G031082F00LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G031082F00LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge62 : (q11EdgeS005G031082F00LogK : Rat) = N3.frac (-1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (q11EdgeS005G031082F00LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((937676516457 : Int) * 137438953472 - (117209564557 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G031082F00LogUp - q11EdgeS005G031082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (937676516456 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (117209564557 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (937676516456 : Int) = (1 : Int) * 1099511627776 * (117209564557 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082F00LogUp - q11EdgeS005G031082F00LogDown) / q11EdgeS005G031082F00LogDown) = N3.frac (1) (937676516456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22482438232394424691412476605185885643175263039640752440540856573320728888539093648919117169950080621066493747361103829663294833 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (9407095901148382115613504025839698946203833471173417918014362340711810257901997880079329949370371226228570465534319718911233817866206783698561400832 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (724346384388425422902239809989656818857695177280353179687105900234809389858453836766108406101518584419599925846142618356165003975697922344789227864064 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-3579572004250056277314539368082804880687528625024480637670476303027790471586530867799059899098231784677970960558026735858573160 : Int) * 9407095901148382115613504025839698946203833471173417918014362340711810257901997880079329949370371226228570465534319718911233817866206783698561400832 - (95011446628740637335472571353865912048783982206288252711900745655985107559242098990335391387928712934480838357054285757579910888671875 : Int) * 22482438232394424691412476605185885643175263039640752440540856573320728888539093648919117169950080621066493747361103829663294833) * (724346384388425422902239809989656818857695177280353179687105900234809389858453836766108406101518584419599925846142618356165003975697922344789227864064 : Int) = (-115327795505771458468516007746569657995604547631671085700118602359565096910067054403993645828824189782944912989835311764884366228844790335427267127655 : Int) * 22482438232394424691412476605185885643175263039640752440540856573320728888539093648919117169950080621066493747361103829663294833 * 9407095901148382115613504025839698946203833471173417918014362340711810257901997880079329949370371226228570465534319718911233817866206783698561400832 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082F00LogY) * q11EdgeS005G031082F00LogP6) / ((1 : Rat) - (q11EdgeS005G031082F00LogY ^ 2))))) = N3.frac (-115327795505771458468516007746569657995604547631671085700118602359565096910067054403993645828824189782944912989835311764884366228844790335427267127655) (724346384388425422902239809989656818857695177280353179687105900234809389858453836766108406101518584419599925846142618356165003975697922344789227864064) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G031082F00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (724346384388425422902239809989656818857695177280353179687105900234809389858453836766108406101518584419599925846142618356165003975697922344789227864064 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (345395271486485206080551056856945428303573216095139112323334646336941428117014807112745478678473751268196070597716626337130071628426514789957632000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-115327795505771458468516007746569657995604547631671085700118602359565096910067054403993645828824189782944912989835311764884366228844790335427267127655 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 724346384388425422902239809989656818857695177280353179687105900234809389858453836766108406101518584419599925846142618356165003975697922344789227864064) * (345395271486485206080551056856945428303573216095139112323334646336941428117014807112745478678473751268196070597716626337130071628426514789957632000000000000000000000 : Int) = (-294402336880397284186218922543262617647401187838579971769734890175295462160057407940457216235854352112402039142040451039297370074504896840864315698557436569145500051 : Int) * 724346384388425422902239809989656818857695177280353179687105900234809389858453836766108406101518584419599925846142618356165003975697922344789227864064 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082F00LogY) * q11EdgeS005G031082F00LogP6) / ((1 : Rat) - (q11EdgeS005G031082F00LogY ^ 2))))) + ((q11EdgeS005G031082F00LogK : Rat) * L2.hi)) = N3.frac (-294402336880397284186218922543262617647401187838579971769734890175295462160057407940457216235854352112402039142040451039297370074504896840864315698557436569145500051) (345395271486485206080551056856945428303573216095139112323334646336941428117014807112745478678473751268196070597716626337130071628426514789957632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22482438232394424691412476605185885643175263039640752440540856573320728888539093648919117169950080621066493747361103829663294833 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (9407095901148382115613504025839698946203833471173417918014362340711810257901997880079329949370371226228570465534319718911233817866206783698561400832 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (241448794796141807634079936663218939619231725760117726562368633411603129952817945588702802033839528139866641948714206118721667991899307448263075954688 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-3579572004250056277314539368082804880687528625024480637670476303027790471586530867799059899098231784677970960558026735858573160 : Int) * 9407095901148382115613504025839698946203833471173417918014362340711810257901997880079329949370371226228570465534319718911233817866206783698561400832 + (95011446628740637335472571353865912048783982206288252711900745655985107559242098990335391387928712934480838357054285757579910888671875 : Int) * 22482438232394424691412476605185885643175263039640752440540856573320728888539093648919117169950080621066493747361103829663294833) * (241448794796141807634079936663218939619231725760117726562368633411603129952817945588702802033839528139866641948714206118721667991899307448263075954688 : Int) = (-38442598501918942235245060562806665073205350760405190988952944656215821398412010899143174181859892710890390656014467238592459956279374343050137219635 : Int) * 22482438232394424691412476605185885643175263039640752440540856573320728888539093648919117169950080621066493747361103829663294833 * 9407095901148382115613504025839698946203833471173417918014362340711810257901997880079329949370371226228570465534319718911233817866206783698561400832 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082F00LogY) * q11EdgeS005G031082F00LogP6) / ((1 : Rat) - (q11EdgeS005G031082F00LogY ^ 2))))) = N3.frac (-38442598501918942235245060562806665073205350760405190988952944656215821398412010899143174181859892710890390656014467238592459956279374343050137219635) (241448794796141807634079936663218939619231725760117726562368633411603129952817945588702802033839528139866641948714206118721667991899307448263075954688) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (241448794796141807634079936663218939619231725760117726562368633411603129952817945588702802033839528139866641948714206118721667991899307448263075954688 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (937676516456 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (241448794796141807634079936663218939619231725760117726562368633411603129952817945588702802033839528139866641948714206118721667991899307448263075954688 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-38442598501918942235245060562806665073205350760405190988952944656215821398412010899143174181859892710890390656014467238592459956279374343050137219635 : Int) * 937676516456 + (1 : Int) * 241448794796141807634079936663218939619231725760117726562368633411603129952817945588702802033839528139866641948714206118721667991899307448263075954688) * (241448794796141807634079936663218939619231725760117726562368633411603129952817945588702802033839528139866641948714206118721667991899307448263075954688 : Int) = (-38442598501661445336731796291280394462363648139503234508015732434026607628987373147956086618020988940239383535427683347162314816943736460385228468787 : Int) * 241448794796141807634079936663218939619231725760117726562368633411603129952817945588702802033839528139866641948714206118721667991899307448263075954688 * 937676516456 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082F00LogY) * q11EdgeS005G031082F00LogP6) / ((1 : Rat) - (q11EdgeS005G031082F00LogY ^ 2))))) + ((q11EdgeS005G031082F00LogUp - q11EdgeS005G031082F00LogDown) / q11EdgeS005G031082F00LogDown)) = N3.frac (-38442598501661445336731796291280394462363648139503234508015732434026607628987373147956086618020988940239383535427683347162314816943736460385228468787) (241448794796141807634079936663218939619231725760117726562368633411603129952817945588702802033839528139866641948714206118721667991899307448263075954688) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G031082F00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (241448794796141807634079936663218939619231725760117726562368633411603129952817945588702802033839528139866641948714206118721667991899307448263075954688 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (115131757162161735360183685618981809434524405365046370774444882112313809372338269037581826226157917089398690199238875445710023876142171596652544000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-38442598501661445336731796291280394462363648139503234508015732434026607628987373147956086618020988940239383535427683347162314816943736460385228468787 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 241448794796141807634079936663218939619231725760117726562368633411603129952817945588702802033839528139866641948714206118721667991899307448263075954688) * (115131757162161735360183685618981809434524405365046370774444882112313809372338269037581826226157917089398690199238875445710023876142171596652544000000000000000000000 : Int) = (-98134112293340651649896688555452249064932958738788386338856055604002571401134597828672017507367888997751123174215099918071037378728925362743462669148671991588566223 : Int) * 241448794796141807634079936663218939619231725760117726562368633411603129952817945588702802033839528139866641948714206118721667991899307448263075954688 * 1000000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082F00LogY) * q11EdgeS005G031082F00LogP6) / ((1 : Rat) - (q11EdgeS005G031082F00LogY ^ 2))))) + ((q11EdgeS005G031082F00LogUp - q11EdgeS005G031082F00LogDown) / q11EdgeS005G031082F00LogDown)) + ((q11EdgeS005G031082F00LogK : Rat) * L2.lo)) = N3.frac (-98134112293340651649896688555452249064932958738788386338856055604002571401134597828672017507367888997751123174215099918071037378728925362743462669148671991588566223) (115131757162161735360183685618981809434524405365046370774444882112313809372338269037581826226157917089398690199238875445710023876142171596652544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (345395271486485206080551056856945428303573216095139112323334646336941428117014807112745478678473751268196070597716626337130071628426514789957632000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (-937183625159 : Int) * 345395271486485206080551056856945428303573216095139112323334646336941428117014807112745478678473751268196070597716626337130071628426514789957632000000000000000000000 ≤ (-294402336880397284186218922543262617647401187838579971769734890175295462160057407940457216235854352112402039142040451039297370074504896840864315698557436569145500051 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-294402336880397284186218922543262617647401187838579971769734890175295462160057407940457216235854352112402039142040451039297370074504896840864315698557436569145500051 : Int) * 1099511627776 < ((-937183625159 : Int)+1) * 345395271486485206080551056856945428303573216095139112323334646336941428117014807112745478678473751268196070597716626337130071628426514789957632000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082F00LogY) * q11EdgeS005G031082F00LogP6) / ((1 : Rat) - (q11EdgeS005G031082F00LogY ^ 2))))) + ((q11EdgeS005G031082F00LogK : Rat) * L2.hi))) = N3.frac (-937183625159) 1099511627776 := root129_rdn_cert (-937183625159 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (115131757162161735360183685618981809434524405365046370774444882112313809372338269037581826226157917089398690199238875445710023876142171596652544000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((-937183625157 : Int)-1) * 115131757162161735360183685618981809434524405365046370774444882112313809372338269037581826226157917089398690199238875445710023876142171596652544000000000000000000000 < (-98134112293340651649896688555452249064932958738788386338856055604002571401134597828672017507367888997751123174215099918071037378728925362743462669148671991588566223 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-98134112293340651649896688555452249064932958738788386338856055604002571401134597828672017507367888997751123174215099918071037378728925362743462669148671991588566223 : Int) * 1099511627776 ≤ (-937183625157 : Int) * 115131757162161735360183685618981809434524405365046370774444882112313809372338269037581826226157917089398690199238875445710023876142171596652544000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082F00LogY) * q11EdgeS005G031082F00LogP6) / ((1 : Rat) - (q11EdgeS005G031082F00LogY ^ 2))))) + ((q11EdgeS005G031082F00LogUp - q11EdgeS005G031082F00LogDown) / q11EdgeS005G031082F00LogDown)) + ((q11EdgeS005G031082F00LogK : Rat) * L2.lo))) = N3.frac (-937183625157) 1099511627776 := root129_rup_cert (-937183625157 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G031082F00LogPositive.lo = N3.frac (-937183625159) (1099511627776) := by simp only [q11EdgeS005G031082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G031082F00LogPositive.hi = N3.frac (-937183625157) (1099511627776) := by simp only [q11EdgeS005G031082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-937183625159 : Int) * 1099511627776 = (-937183625159 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082F00LogY) * q11EdgeS005G031082F00LogP6) / ((1 : Rat) - (q11EdgeS005G031082F00LogY ^ 2))))) + ((q11EdgeS005G031082F00LogK : Rat) * L2.hi))) = q11EdgeS005G031082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-937183625157 : Int) * 1099511627776 = (-937183625157 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G031082F00LogY * q11EdgeS005G031082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082F00LogY) * q11EdgeS005G031082F00LogP6) / ((1 : Rat) - (q11EdgeS005G031082F00LogY ^ 2))))) + ((q11EdgeS005G031082F00LogUp - q11EdgeS005G031082F00LogDown) / q11EdgeS005G031082F00LogDown)) + ((q11EdgeS005G031082F00LogK : Rat) * L2.lo))) = q11EdgeS005G031082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G031082F00LogValue : QI := ⟨((-937183625159 : Rat) / 1099511627776), ((-937183625157 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G031082F00LogValue_exact : logI q11EdgeS005G031082F00LogArgument = q11EdgeS005G031082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G031082F00LogArgument q11EdgeS005G031082F00LogK q11EdgeS005G031082F00LogPositive q11EdgeS005G031082F00LogValue q11EdgeS005G031082F00LogK_exact q11EdgeS005G031082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F00LogArgument = N3.frac (88403096562624597126086884815568257331321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (207321460858047141582429878684808025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 207321460858047141582429878684808025000000 < (88403096562624597126086884815568257331321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G031082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082F00LogPositive.lo = N3.frac (-937183625159) (1099511627776) := by simp only [q11EdgeS005G031082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G031082F00LogPositive.hi = N3.frac (-937183625157) (1099511627776) := by simp only [q11EdgeS005G031082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G031082F00LogValue.lo = N3.frac (-937183625159) (1099511627776) := by simp only [q11EdgeS005G031082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G031082F00LogValue.hi = N3.frac (-937183625157) (1099511627776) := by simp only [q11EdgeS005G031082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-937183625159 : Int) * 1099511627776 = (-937183625159 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082F00LogPositive.lo = q11EdgeS005G031082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-937183625157 : Int) * 1099511627776 = (-937183625157 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G031082F00LogPositive.hi = q11EdgeS005G031082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G031082F00AtanMagnitude : Rat := ((209206511232694095861 : Rat) / 211271702365625000000)
def q11EdgeS005G031082F00AtanReduced : Rat := ((209206511232694095861 : Rat) / 211271702365625000000)
def q11EdgeS005G031082F00AtanRatio : Rat := ((203010937833901383444 : Rat) / 1472706343160582287583)
def q11EdgeS005G031082F00AtanDown : Rat := ((75783229885 : Rat) / 549755813888)
def q11EdgeS005G031082F00AtanUp : Rat := ((151566459771 : Rat) / 1099511627776)
def q11EdgeS005G031082F00AtanIndex : Nat := 3
theorem q11EdgeS005G031082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G031082F00AtanArgument = q11EdgeS005G031082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G031082F00AtanArgument = N3.frac (209206511232694095861) (211271702365625000000) := by simp only [q11EdgeS005G031082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 211271702365625000000 ≤ (209206511232694095861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G031082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G031082F00AtanMagnitude = N3.frac (209206511232694095861) (211271702365625000000) := by simp only [q11EdgeS005G031082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (209206511232694095861 : Int) * 211271702365625000000 = (209206511232694095861 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G031082F00AtanArgument = q11EdgeS005G031082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G031082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082F00AtanMagnitude = q11EdgeS005G031082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G031082F00AtanMagnitude = N3.frac (209206511232694095861) (211271702365625000000) := by simp only [q11EdgeS005G031082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (209206511232694095861 : Int) * 1 ≤ (1 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G031082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G031082F00AtanReduced = N3.frac (209206511232694095861) (211271702365625000000) := by simp only [q11EdgeS005G031082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (209206511232694095861 : Int) * 211271702365625000000 = (209206511232694095861 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G031082F00AtanMagnitude = q11EdgeS005G031082F00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G031082F00AtanIndex_exact : atIdx q11EdgeS005G031082F00AtanReduced = q11EdgeS005G031082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G031082F00AtanReduced = N3.frac (209206511232694095861) (211271702365625000000) := by simp only [q11EdgeS005G031082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 211271702365625000000 ≤ (209206511232694095861 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 211271702365625000000 ≤ (209206511232694095861 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 211271702365625000000 ≤ (209206511232694095861 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G031082F00AtanIndex]
theorem q11EdgeS005G031082F00AtanRatio_exact : (q11EdgeS005G031082F00AtanReduced - (q11EdgeS005G031082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082F00AtanReduced * ((q11EdgeS005G031082F00AtanIndex : Rat) / 4)) = q11EdgeS005G031082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G031082F00AtanReduced = N3.frac (209206511232694095861) (211271702365625000000) := by simp only [q11EdgeS005G031082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G031082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G031082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G031082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G031082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((209206511232694095861 : Int) * 4 - (3 : Int) * 211271702365625000000) * (211271702365625000000 : Int) = (50752734458475345861 : Int) * 211271702365625000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082F00AtanReduced - ((q11EdgeS005G031082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (50752734458475345861) (211271702365625000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (845086809462500000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (209206511232694095861 : Int) * (3 : Int) * (845086809462500000000 : Int) = (627619533698082287583 : Int) * 211271702365625000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082F00AtanReduced * ((q11EdgeS005G031082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (627619533698082287583) (845086809462500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (845086809462500000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (845086809462500000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 845086809462500000000 + (627619533698082287583 : Int) * 1) * (845086809462500000000 : Int) = (1472706343160582287583 : Int) * 1 * 845086809462500000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G031082F00AtanReduced * ((q11EdgeS005G031082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1472706343160582287583) (845086809462500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (845086809462500000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1472706343160582287583 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1472706343160582287583 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (50752734458475345861 : Int) * 845086809462500000000 * (1472706343160582287583 : Int) = (203010937833901383444 : Int) * 211271702365625000000 * (1472706343160582287583 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G031082F00AtanReduced - ((q11EdgeS005G031082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082F00AtanReduced * ((q11EdgeS005G031082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (203010937833901383444) (1472706343160582287583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G031082F00AtanRatio = N3.frac (203010937833901383444) (1472706343160582287583) := by simp only [q11EdgeS005G031082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1472706343160582287583 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1472706343160582287583 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (203010937833901383444 : Int) * 1472706343160582287583 = (203010937833901383444 : Int) * 1472706343160582287583 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082F00AtanReduced - ((q11EdgeS005G031082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082F00AtanReduced * ((q11EdgeS005G031082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082F00AtanDown_exact : rdn q11EdgeS005G031082F00AtanRatio = q11EdgeS005G031082F00AtanDown := by
  have hBridge1 : q11EdgeS005G031082F00AtanRatio = N3.frac (203010937833901383444) (1472706343160582287583) := by simp only [q11EdgeS005G031082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1472706343160582287583 : Nat) := by decide +kernel
  have hInt3 : (151566459770 : Int) * 1472706343160582287583 ≤ (203010937833901383444 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (203010937833901383444 : Int) * 1099511627776 < ((151566459770 : Int)+1) * 1472706343160582287583 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G031082F00AtanRatio) = N3.frac (151566459770) 1099511627776 := root129_rdn_cert (151566459770 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082F00AtanDown = N3.frac (75783229885) (549755813888) := by simp only [q11EdgeS005G031082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (151566459770 : Int) * 549755813888 = (75783229885 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G031082F00AtanRatio) = q11EdgeS005G031082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G031082F00AtanUp_exact : rup q11EdgeS005G031082F00AtanRatio = q11EdgeS005G031082F00AtanUp := by
  have hBridge1 : q11EdgeS005G031082F00AtanRatio = N3.frac (203010937833901383444) (1472706343160582287583) := by simp only [q11EdgeS005G031082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1472706343160582287583 : Nat) := by decide +kernel
  have hInt3 : ((151566459771 : Int)-1) * 1472706343160582287583 < (203010937833901383444 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (203010937833901383444 : Int) * 1099511627776 ≤ (151566459771 : Int) * 1472706343160582287583 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G031082F00AtanRatio) = N3.frac (151566459771) 1099511627776 := root129_rup_cert (151566459771 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082F00AtanUp = N3.frac (151566459771) (1099511627776) := by simp only [q11EdgeS005G031082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (151566459771 : Int) * 1099511627776 = (151566459771 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G031082F00AtanRatio) = q11EdgeS005G031082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G031082F00AtanH0 : Rat := ((157873916322263808358865440540514936794867211620953614542743219741287854929919579717434606598438978688797435179348151387 : Rat) / (63 * 2 ^ 390))
def q11EdgeS005G031082F00AtanH1 : Rat := ((173246682089297080219653964225177235965970926737978857728421589548155757627412486425189345866301 : Rat) / (63 * 2 ^ 312))
def q11EdgeS005G031082F00AtanH2 : Rat := ((1715976703248883251439348396441035114617629327242316340897025181107394967 : Rat) / (315 * 2 ^ 234))
def q11EdgeS005G031082F00AtanH3 : Rat := ((810133360725626860437850395553606856464901352749 : Rat) / (63 * 2 ^ 156))
def q11EdgeS005G031082F00AtanH4 : Rat := ((297532556595818674220269 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G031082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082F00AtanP1 : Rat := ((5743097931802757113225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G031082F00AtanP2 : Rat := ((32983173854277106193760479457783335469900625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G031082F00AtanP3 : Rat := ((189425597546789621510310881270873405780087255852436049602623265625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G031082F00AtanP4 : Rat := ((1087889757501468896845720995823547234919854614584039992479352598746325682975347375390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G031082F00AtanP5 : Rat := ((6247857416336088992174437137646470060750071047622095911069604398600172026334381594953145142207033531728515625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G031082F00AtanP6 : Rat := ((35882057005958310274968250872051655187603489618280578909150170232883459209748100778988474755882073073210211282859831522539306640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G031082F00AtanH6_exact : hsum (-q11EdgeS005G031082F00AtanDown ^ 2) 6 0 = q11EdgeS005G031082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G031082F00AtanDown = N3.frac (75783229885) (549755813888) := by simp only [q11EdgeS005G031082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75783229885 : Int) * (75783229885 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5743097931802757113225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F00AtanDown ^ 2) = (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) := pow_two q11EdgeS005G031082F00AtanDown
  have hBridge8 : (q11EdgeS005G031082F00AtanDown ^ 2) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F00AtanDown ^ 2)) = N3.frac (-5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G031082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G031082F00AtanH5_exact : hsum (-q11EdgeS005G031082F00AtanDown ^ 2) 5 1 = q11EdgeS005G031082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G031082F00AtanDown = N3.frac (75783229885) (549755813888) := by simp only [q11EdgeS005G031082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75783229885 : Int) * (75783229885 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5743097931802757113225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F00AtanDown ^ 2) = (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) := pow_two q11EdgeS005G031082F00AtanDown
  have hBridge8 : (q11EdgeS005G031082F00AtanDown ^ 2) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F00AtanDown ^ 2)) = N3.frac (-5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5743097931802757113225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH6)) = q11EdgeS005G031082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F00AtanDown ^ 2) 5 0 q11EdgeS005G031082F00AtanH6 q11EdgeS005G031082F00AtanH5 q11EdgeS005G031082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1fb8f81c10ce29e0 : q11EdgeS005G031082F00AtanH4 = N3.frac (297532556595818674220269) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F00AtanH4_exact : hsum (-q11EdgeS005G031082F00AtanDown ^ 2) 4 2 = q11EdgeS005G031082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G031082F00AtanDown = N3.frac (75783229885) (549755813888) := by simp only [q11EdgeS005G031082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75783229885 : Int) * (75783229885 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5743097931802757113225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F00AtanDown ^ 2) = (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) := pow_two q11EdgeS005G031082F00AtanDown
  have hBridge8 : (q11EdgeS005G031082F00AtanDown ^ 2) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F00AtanDown ^ 2)) = N3.frac (-5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F00AtanH4 = N3.frac (297532556595818674220269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1fb8f81c10ce29e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-5743097931802757113225 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-522099811982068828475 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH5) = N3.frac (-522099811982068828475) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-522099811982068828475 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (297532556595818674220269 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH5)) = N3.frac (297532556595818674220269) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (297532556595818674220269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (297532556595818674220269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH5)) = q11EdgeS005G031082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F00AtanDown ^ 2) 4 1 q11EdgeS005G031082F00AtanH5 q11EdgeS005G031082F00AtanH4 q11EdgeS005G031082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ef1f7b6bf8f17519 : q11EdgeS005G031082F00AtanH3 = N3.frac (810133360725626860437850395553606856464901352749) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F00AtanH3_exact : hsum (-q11EdgeS005G031082F00AtanDown ^ 2) 3 3 = q11EdgeS005G031082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G031082F00AtanDown = N3.frac (75783229885) (549755813888) := by simp only [q11EdgeS005G031082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75783229885 : Int) * (75783229885 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5743097931802757113225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F00AtanDown ^ 2) = (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) := pow_two q11EdgeS005G031082F00AtanDown
  have hBridge8 : (q11EdgeS005G031082F00AtanDown ^ 2) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F00AtanDown ^ 2)) = N3.frac (-5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F00AtanH3 = N3.frac (810133360725626860437850395553606856464901352749) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ef1f7b6bf8f17519
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F00AtanH4 = N3.frac (297532556595818674220269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1fb8f81c10ce29e0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-5743097931802757113225 : Int) * (297532556595818674220269 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-1708758610429433007388903264186048870222957525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH4) = N3.frac (-1708758610429433007388903264186048870222957525) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-1708758610429433007388903264186048870222957525 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (810133360725626860437850395553606856464901352749 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH4)) = N3.frac (810133360725626860437850395553606856464901352749) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (810133360725626860437850395553606856464901352749 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (810133360725626860437850395553606856464901352749 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH4)) = q11EdgeS005G031082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F00AtanDown ^ 2) 3 2 q11EdgeS005G031082F00AtanH4 q11EdgeS005G031082F00AtanH3 q11EdgeS005G031082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c936305bdad95d41 : q11EdgeS005G031082F00AtanH2 = N3.frac (1715976703248883251439348396441035114617629327242316340897025181107394967) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F00AtanH2_exact : hsum (-q11EdgeS005G031082F00AtanDown ^ 2) 2 4 = q11EdgeS005G031082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G031082F00AtanDown = N3.frac (75783229885) (549755813888) := by simp only [q11EdgeS005G031082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75783229885 : Int) * (75783229885 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5743097931802757113225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F00AtanDown ^ 2) = (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) := pow_two q11EdgeS005G031082F00AtanDown
  have hBridge8 : (q11EdgeS005G031082F00AtanDown ^ 2) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F00AtanDown ^ 2)) = N3.frac (-5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F00AtanH2 = N3.frac (1715976703248883251439348396441035114617629327242316340897025181107394967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c936305bdad95d41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F00AtanH3 = N3.frac (810133360725626860437850395553606856464901352749) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ef1f7b6bf8f17519
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-5743097931802757113225 : Int) * (810133360725626860437850395553606856464901352749 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-4652675228467764598842016170555059880010026748924214200786184658005525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH3) = N3.frac (-4652675228467764598842016170555059880010026748924214200786184658005525) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-4652675228467764598842016170555059880010026748924214200786184658005525 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1715976703248883251439348396441035114617629327242316340897025181107394967 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH3)) = N3.frac (1715976703248883251439348396441035114617629327242316340897025181107394967) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1715976703248883251439348396441035114617629327242316340897025181107394967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1715976703248883251439348396441035114617629327242316340897025181107394967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH3)) = q11EdgeS005G031082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F00AtanDown ^ 2) 2 3 q11EdgeS005G031082F00AtanH3 q11EdgeS005G031082F00AtanH2 q11EdgeS005G031082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ade6892b19623447 : q11EdgeS005G031082F00AtanH1 = N3.frac (173246682089297080219653964225177235965970926737978857728421589548155757627412486425189345866301) (((63 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F00AtanH1_exact : hsum (-q11EdgeS005G031082F00AtanDown ^ 2) 1 5 = q11EdgeS005G031082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G031082F00AtanDown = N3.frac (75783229885) (549755813888) := by simp only [q11EdgeS005G031082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75783229885 : Int) * (75783229885 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5743097931802757113225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F00AtanDown ^ 2) = (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) := pow_two q11EdgeS005G031082F00AtanDown
  have hBridge8 : (q11EdgeS005G031082F00AtanDown ^ 2) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F00AtanDown ^ 2)) = N3.frac (-5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F00AtanH1 = N3.frac (173246682089297080219653964225177235965970926737978857728421589548155757627412486425189345866301) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ade6892b19623447
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F00AtanH2 = N3.frac (1715976703248883251439348396441035114617629327242316340897025181107394967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c936305bdad95d41
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-5743097931802757113225 : Int) * (1715976703248883251439348396441035114617629327242316340897025181107394967 : Int) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (-1971004451090074976812660109043835935032178611590314806296667343510704253030683693881762827715 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH2) = N3.frac (-1971004451090074976812660109043835935032178611590314806296667343510704253030683693881762827715) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 312 : Nat) : Int) + (-1971004451090074976812660109043835935032178611590314806296667343510704253030683693881762827715 : Int) * 3) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (173246682089297080219653964225177235965970926737978857728421589548155757627412486425189345866301 : Int) * 3 * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH2)) = N3.frac (173246682089297080219653964225177235965970926737978857728421589548155757627412486425189345866301) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (173246682089297080219653964225177235965970926737978857728421589548155757627412486425189345866301 : Int) * ((63 * 2 ^ 312 : Nat) : Int) = (173246682089297080219653964225177235965970926737978857728421589548155757627412486425189345866301 : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH2)) = q11EdgeS005G031082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F00AtanDown ^ 2) 1 4 q11EdgeS005G031082F00AtanH2 q11EdgeS005G031082F00AtanH1 q11EdgeS005G031082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_42a4f0931aef0842 : q11EdgeS005G031082F00AtanH0 = N3.frac (157873916322263808358865440540514936794867211620953614542743219741287854929919579717434606598438978688797435179348151387) (((63 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F00AtanH0_exact : hsum (-q11EdgeS005G031082F00AtanDown ^ 2) 0 6 = q11EdgeS005G031082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G031082F00AtanDown = N3.frac (75783229885) (549755813888) := by simp only [q11EdgeS005G031082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75783229885 : Int) * (75783229885 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5743097931802757113225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F00AtanDown ^ 2) = (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) := pow_two q11EdgeS005G031082F00AtanDown
  have hBridge8 : (q11EdgeS005G031082F00AtanDown ^ 2) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F00AtanDown ^ 2)) = N3.frac (-5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F00AtanH0 = N3.frac (157873916322263808358865440540514936794867211620953614542743219741287854929919579717434606598438978688797435179348151387) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_42a4f0931aef0842
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F00AtanH1 = N3.frac (173246682089297080219653964225177235965970926737978857728421589548155757627412486425189345866301) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ade6892b19623447
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-5743097931802757113225 : Int) * (173246682089297080219653964225177235965970926737978857728421589548155757627412486425189345866301 : Int) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (-994972661598731825043649143264114067214297117563066422424299264630895252757173467787714941257001174934888877568930725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH1) = N3.frac (-994972661598731825043649143264114067214297117563066422424299264630895252757173467787714941257001174934888877568930725) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 390 : Nat) : Int) + (-994972661598731825043649143264114067214297117563066422424299264630895252757173467787714941257001174934888877568930725 : Int) * 1) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (157873916322263808358865440540514936794867211620953614542743219741287854929919579717434606598438978688797435179348151387 : Int) * 1 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH1)) = N3.frac (157873916322263808358865440540514936794867211620953614542743219741287854929919579717434606598438978688797435179348151387) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (157873916322263808358865440540514936794867211620953614542743219741287854929919579717434606598438978688797435179348151387 : Int) * ((63 * 2 ^ 390 : Nat) : Int) = (157873916322263808358865440540514936794867211620953614542743219741287854929919579717434606598438978688797435179348151387 : Int) * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082F00AtanDown ^ 2)) * q11EdgeS005G031082F00AtanH1)) = q11EdgeS005G031082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F00AtanDown ^ 2) 0 5 q11EdgeS005G031082F00AtanH1 q11EdgeS005G031082F00AtanH0 q11EdgeS005G031082F00AtanH1_exact hBridge33
theorem q11EdgeS005G031082F00AtanP0_exact : (q11EdgeS005G031082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G031082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c43d11cd08059062 : q11EdgeS005G031082F00AtanP1 = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F00AtanP1_exact : (q11EdgeS005G031082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G031082F00AtanP1 = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c43d11cd08059062
  have hBridge2 : q11EdgeS005G031082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F00AtanDown = N3.frac (75783229885) (549755813888) := by simp only [q11EdgeS005G031082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75783229885 : Int) * (75783229885 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5743097931802757113225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F00AtanDown ^ 2) = (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) := pow_two q11EdgeS005G031082F00AtanDown
  have hBridge10 : (q11EdgeS005G031082F00AtanDown ^ 2) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5743097931802757113225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5743097931802757113225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F00AtanP0 * (q11EdgeS005G031082F00AtanDown ^ 2)) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5743097931802757113225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (5743097931802757113225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F00AtanP0 * (q11EdgeS005G031082F00AtanDown ^ 2)) = q11EdgeS005G031082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F00AtanDown ^ 2) 0 q11EdgeS005G031082F00AtanP0 q11EdgeS005G031082F00AtanP1 q11EdgeS005G031082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2785d49e12f1da5c : q11EdgeS005G031082F00AtanP2 = N3.frac (32983173854277106193760479457783335469900625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F00AtanP2_exact : (q11EdgeS005G031082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G031082F00AtanP2 = N3.frac (32983173854277106193760479457783335469900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2785d49e12f1da5c
  have hBridge2 : q11EdgeS005G031082F00AtanP1 = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c43d11cd08059062
  have hBridge3 : q11EdgeS005G031082F00AtanDown = N3.frac (75783229885) (549755813888) := by simp only [q11EdgeS005G031082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75783229885 : Int) * (75783229885 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5743097931802757113225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F00AtanDown ^ 2) = (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) := pow_two q11EdgeS005G031082F00AtanDown
  have hBridge10 : (q11EdgeS005G031082F00AtanDown ^ 2) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5743097931802757113225 : Int) * (5743097931802757113225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (32983173854277106193760479457783335469900625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F00AtanP1 * (q11EdgeS005G031082F00AtanDown ^ 2)) = N3.frac (32983173854277106193760479457783335469900625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32983173854277106193760479457783335469900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (32983173854277106193760479457783335469900625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F00AtanP1 * (q11EdgeS005G031082F00AtanDown ^ 2)) = q11EdgeS005G031082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F00AtanDown ^ 2) 1 q11EdgeS005G031082F00AtanP1 q11EdgeS005G031082F00AtanP2 q11EdgeS005G031082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_78fad530e1ac53c0 : q11EdgeS005G031082F00AtanP3 = N3.frac (189425597546789621510310881270873405780087255852436049602623265625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F00AtanP3_exact : (q11EdgeS005G031082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G031082F00AtanP3 = N3.frac (189425597546789621510310881270873405780087255852436049602623265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_78fad530e1ac53c0
  have hBridge2 : q11EdgeS005G031082F00AtanP2 = N3.frac (32983173854277106193760479457783335469900625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2785d49e12f1da5c
  have hBridge3 : q11EdgeS005G031082F00AtanDown = N3.frac (75783229885) (549755813888) := by simp only [q11EdgeS005G031082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75783229885 : Int) * (75783229885 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5743097931802757113225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F00AtanDown ^ 2) = (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) := pow_two q11EdgeS005G031082F00AtanDown
  have hBridge10 : (q11EdgeS005G031082F00AtanDown ^ 2) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32983173854277106193760479457783335469900625 : Int) * (5743097931802757113225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (189425597546789621510310881270873405780087255852436049602623265625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F00AtanP2 * (q11EdgeS005G031082F00AtanDown ^ 2)) = N3.frac (189425597546789621510310881270873405780087255852436049602623265625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (189425597546789621510310881270873405780087255852436049602623265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (189425597546789621510310881270873405780087255852436049602623265625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F00AtanP2 * (q11EdgeS005G031082F00AtanDown ^ 2)) = q11EdgeS005G031082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F00AtanDown ^ 2) 2 q11EdgeS005G031082F00AtanP2 q11EdgeS005G031082F00AtanP3 q11EdgeS005G031082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4f918e72bd8dfc00 : q11EdgeS005G031082F00AtanP4 = N3.frac (1087889757501468896845720995823547234919854614584039992479352598746325682975347375390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F00AtanP4_exact : (q11EdgeS005G031082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G031082F00AtanP4 = N3.frac (1087889757501468896845720995823547234919854614584039992479352598746325682975347375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4f918e72bd8dfc00
  have hBridge2 : q11EdgeS005G031082F00AtanP3 = N3.frac (189425597546789621510310881270873405780087255852436049602623265625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_78fad530e1ac53c0
  have hBridge3 : q11EdgeS005G031082F00AtanDown = N3.frac (75783229885) (549755813888) := by simp only [q11EdgeS005G031082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75783229885 : Int) * (75783229885 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5743097931802757113225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F00AtanDown ^ 2) = (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) := pow_two q11EdgeS005G031082F00AtanDown
  have hBridge10 : (q11EdgeS005G031082F00AtanDown ^ 2) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (189425597546789621510310881270873405780087255852436049602623265625 : Int) * (5743097931802757113225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1087889757501468896845720995823547234919854614584039992479352598746325682975347375390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F00AtanP3 * (q11EdgeS005G031082F00AtanDown ^ 2)) = N3.frac (1087889757501468896845720995823547234919854614584039992479352598746325682975347375390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1087889757501468896845720995823547234919854614584039992479352598746325682975347375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1087889757501468896845720995823547234919854614584039992479352598746325682975347375390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F00AtanP3 * (q11EdgeS005G031082F00AtanDown ^ 2)) = q11EdgeS005G031082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F00AtanDown ^ 2) 3 q11EdgeS005G031082F00AtanP3 q11EdgeS005G031082F00AtanP4 q11EdgeS005G031082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c20c5e7447524899 : q11EdgeS005G031082F00AtanP5 = N3.frac (6247857416336088992174437137646470060750071047622095911069604398600172026334381594953145142207033531728515625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F00AtanP5_exact : (q11EdgeS005G031082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G031082F00AtanP5 = N3.frac (6247857416336088992174437137646470060750071047622095911069604398600172026334381594953145142207033531728515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c20c5e7447524899
  have hBridge2 : q11EdgeS005G031082F00AtanP4 = N3.frac (1087889757501468896845720995823547234919854614584039992479352598746325682975347375390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4f918e72bd8dfc00
  have hBridge3 : q11EdgeS005G031082F00AtanDown = N3.frac (75783229885) (549755813888) := by simp only [q11EdgeS005G031082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75783229885 : Int) * (75783229885 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5743097931802757113225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F00AtanDown ^ 2) = (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) := pow_two q11EdgeS005G031082F00AtanDown
  have hBridge10 : (q11EdgeS005G031082F00AtanDown ^ 2) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1087889757501468896845720995823547234919854614584039992479352598746325682975347375390625 : Int) * (5743097931802757113225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6247857416336088992174437137646470060750071047622095911069604398600172026334381594953145142207033531728515625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F00AtanP4 * (q11EdgeS005G031082F00AtanDown ^ 2)) = N3.frac (6247857416336088992174437137646470060750071047622095911069604398600172026334381594953145142207033531728515625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6247857416336088992174437137646470060750071047622095911069604398600172026334381594953145142207033531728515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6247857416336088992174437137646470060750071047622095911069604398600172026334381594953145142207033531728515625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F00AtanP4 * (q11EdgeS005G031082F00AtanDown ^ 2)) = q11EdgeS005G031082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F00AtanDown ^ 2) 4 q11EdgeS005G031082F00AtanP4 q11EdgeS005G031082F00AtanP5 q11EdgeS005G031082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0b328daf7e515588 : q11EdgeS005G031082F00AtanP6 = N3.frac (35882057005958310274968250872051655187603489618280578909150170232883459209748100778988474755882073073210211282859831522539306640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F00AtanP6_exact : (q11EdgeS005G031082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G031082F00AtanP6 = N3.frac (35882057005958310274968250872051655187603489618280578909150170232883459209748100778988474755882073073210211282859831522539306640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0b328daf7e515588
  have hBridge2 : q11EdgeS005G031082F00AtanP5 = N3.frac (6247857416336088992174437137646470060750071047622095911069604398600172026334381594953145142207033531728515625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c20c5e7447524899
  have hBridge3 : q11EdgeS005G031082F00AtanDown = N3.frac (75783229885) (549755813888) := by simp only [q11EdgeS005G031082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75783229885 : Int) * (75783229885 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5743097931802757113225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F00AtanDown ^ 2) = (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanDown) := pow_two q11EdgeS005G031082F00AtanDown
  have hBridge10 : (q11EdgeS005G031082F00AtanDown ^ 2) = N3.frac (5743097931802757113225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6247857416336088992174437137646470060750071047622095911069604398600172026334381594953145142207033531728515625 : Int) * (5743097931802757113225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (35882057005958310274968250872051655187603489618280578909150170232883459209748100778988474755882073073210211282859831522539306640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F00AtanP5 * (q11EdgeS005G031082F00AtanDown ^ 2)) = N3.frac (35882057005958310274968250872051655187603489618280578909150170232883459209748100778988474755882073073210211282859831522539306640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35882057005958310274968250872051655187603489618280578909150170232883459209748100778988474755882073073210211282859831522539306640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (35882057005958310274968250872051655187603489618280578909150170232883459209748100778988474755882073073210211282859831522539306640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F00AtanP5 * (q11EdgeS005G031082F00AtanDown ^ 2)) = q11EdgeS005G031082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F00AtanDown ^ 2) 5 q11EdgeS005G031082F00AtanP5 q11EdgeS005G031082F00AtanP6 q11EdgeS005G031082F00AtanP5_exact hBridge19
def q11EdgeS005G031082F00AtanSeries : QI := ⟨((47007429953788426172672627139843791528900990147094635437520111119625152555158113399787310902015738256497434038147420834277007664597853857156355267925838765 : Rat) / (819 * 2 ^ 507)), ((47007429954443151343168490557681918428235232111086524226454532197436609723707872858006071639632489024577070742085791075625839554606645066422409287172158547 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS005G031082F00AtanShifted : QI := ⟨((127710700335566626085248718637000177037319197016938591985586851615472737028115948747345796120958720008855869069702282054852930707052138833091814597558579834192372890419857 : Rat) / (390529632568359375 * 2 ^ 507)), ((127710700335878823375115652222188611277589556373956929074772373741089880533479828837543843108378537747873908617745094128537276735799340555537346577445845058422455658003823 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS005G031082F00AtanPositive : QI := ⟨((127710700335566626085248718637000177037319197016938591985586851615472737028115948747345796120958720008855869069702282054852930707052138833091814597558579834192372890419857 : Rat) / (390529632568359375 * 2 ^ 507)), ((127710700335878823375115652222188611277589556373956929074772373741089880533479828837543843108378537747873908617745094128537276735799340555537346577445845058422455658003823 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS005G031082F00AtanValue : QI := ⟨((858154172761 : Rat) / 1099511627776), ((214538543191 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a88e20a0981bbb4b : q11EdgeS005G031082F00AtanSeries.lo = N3.frac (47007429953788426172672627139843791528900990147094635437520111119625152555158113399787310902015738256497434038147420834277007664597853857156355267925838765) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_186842ceb4cfe85e : q11EdgeS005G031082F00AtanSeries.hi = N3.frac (47007429954443151343168490557681918428235232111086524226454532197436609723707872858006071639632489024577070742085791075625839554606645066422409287172158547) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F00AtanSeries_exact : atser q11EdgeS005G031082F00AtanRatio = q11EdgeS005G031082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G031082F00AtanRatio q11EdgeS005G031082F00AtanDown q11EdgeS005G031082F00AtanUp q11EdgeS005G031082F00AtanH0 q11EdgeS005G031082F00AtanP6 q11EdgeS005G031082F00AtanSeries
    q11EdgeS005G031082F00AtanDown_exact q11EdgeS005G031082F00AtanUp_exact q11EdgeS005G031082F00AtanH0_exact q11EdgeS005G031082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F00AtanDown = N3.frac (75783229885) (549755813888) := by simp only [q11EdgeS005G031082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082F00AtanUp = N3.frac (151566459771) (1099511627776) := by simp only [q11EdgeS005G031082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082F00AtanH0 = N3.frac (157873916322263808358865440540514936794867211620953614542743219741287854929919579717434606598438978688797435179348151387) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_42a4f0931aef0842
  have hBridge7 : q11EdgeS005G031082F00AtanP6 = N3.frac (35882057005958310274968250872051655187603489618280578909150170232883459209748100778988474755882073073210211282859831522539306640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0b328daf7e515588
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (75783229885 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G031082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (75783229885 : Int) * (157873916322263808358865440540514936794867211620953614542743219741287854929919579717434606598438978688797435179348151387 : Int) * (((63 * 2 ^ 429 : Nat) : Int) : Int) = (11964195293495371932475484258263642111401666986319671253814388580179087736112626074288930134304039004117751904394927161010802600495 : Int) * 549755813888 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanH0) = N3.frac (11964195293495371932475484258263642111401666986319671253814388580179087736112626074288930134304039004117751904394927161010802600495) (((63 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (75783229885 : Int) * (35882057005958310274968250872051655187603489618280578909150170232883459209748100778988474755882073073210211282859831522539306640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2719258174829213442294076516913042306676908055970368009903009880745491175706360754276231160190530399657457876578387372504965834094991455078125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanP6) = N3.frac (2719258174829213442294076516913042306676908055970368009903009880745491175706360754276231160190530399657457876578387372504965834094991455078125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2719258174829213442294076516913042306676908055970368009903009880745491175706360754276231160190530399657457876578387372504965834094991455078125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2719258174829213442294076516913042306676908055970368009903009880745491175706360754276231160190530399657457876578387372504965834094991455078125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanP6) / (13 : Rat)) = N3.frac (2719258174829213442294076516913042306676908055970368009903009880745491175706360754276231160190530399657457876578387372504965834094991455078125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((11964195293495371932475484258263642111401666986319671253814388580179087736112626074288930134304039004117751904394927161010802600495 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2719258174829213442294076516913042306676908055970368009903009880745491175706360754276231160190530399657457876578387372504965834094991455078125 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (47007429953788426172672627139843791528900990147094635437520111119625152555158113399787310902015738256497434038147420834277007664597853857156355267925838765 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanH0) - ((q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanP6) / (13 : Rat))) = N3.frac (47007429953788426172672627139843791528900990147094635437520111119625152555158113399787310902015738256497434038147420834277007664597853857156355267925838765) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((11964195293495371932475484258263642111401666986319671253814388580179087736112626074288930134304039004117751904394927161010802600495 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2719258174829213442294076516913042306676908055970368009903009880745491175706360754276231160190530399657457876578387372504965834094991455078125 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (47007429954131052702701108033572845170032033477735925852572377488872931800132045287926312357054543382681440868504260526725884473533479552252324191265682515 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanH0) + ((q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanP6) / (13 : Rat))) = N3.frac (47007429954131052702701108033572845170032033477735925852572377488872931800132045287926312357054543382681440868504260526725884473533479552252324191265682515) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((151566459771 : Int) * 549755813888 - (75783229885 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G031082F00AtanUp - q11EdgeS005G031082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((47007429954131052702701108033572845170032033477735925852572377488872931800132045287926312357054543382681440868504260526725884473533479552252324191265682515 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 507 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (47007429954443151343168490557681918428235232111086524226454532197436609723707872858006071639632489024577070742085791075625839554606645066422409287172158547 : Int) * ((819 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanH0) + ((q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G031082F00AtanUp - q11EdgeS005G031082F00AtanDown)) = N3.frac (47007429954443151343168490557681918428235232111086524226454532197436609723707872858006071639632489024577070742085791075625839554606645066422409287172158547) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G031082F00AtanSeries.lo = N3.frac (47007429953788426172672627139843791528900990147094635437520111119625152555158113399787310902015738256497434038147420834277007664597853857156355267925838765) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a88e20a0981bbb4b
  have hBridge52 : q11EdgeS005G031082F00AtanSeries.hi = N3.frac (47007429954443151343168490557681918428235232111086524226454532197436609723707872858006071639632489024577070742085791075625839554606645066422409287172158547) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_186842ceb4cfe85e
  have hInt53 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (47007429953788426172672627139843791528900990147094635437520111119625152555158113399787310902015738256497434038147420834277007664597853857156355267925838765 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (47007429953788426172672627139843791528900990147094635437520111119625152555158113399787310902015738256497434038147420834277007664597853857156355267925838765 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanH0) - ((q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanP6) / (13 : Rat))) = q11EdgeS005G031082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (47007429954443151343168490557681918428235232111086524226454532197436609723707872858006071639632489024577070742085791075625839554606645066422409287172158547 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (47007429954443151343168490557681918428235232111086524226454532197436609723707872858006071639632489024577070742085791075625839554606645066422409287172158547 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanH0) + ((q11EdgeS005G031082F00AtanDown * q11EdgeS005G031082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G031082F00AtanUp - q11EdgeS005G031082F00AtanDown)) = q11EdgeS005G031082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2e9a45bd17ac68de : q11EdgeS005G031082F00AtanShifted.lo = N3.frac (127710700335566626085248718637000177037319197016938591985586851615472737028115948747345796120958720008855869069702282054852930707052138833091814597558579834192372890419857) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5be6a1f5df8c06ac : q11EdgeS005G031082F00AtanShifted.hi = N3.frac (127710700335878823375115652222188611277589556373956929074772373741089880533479828837543843108378537747873908617745094128537276735799340555537346577445845058422455658003823) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F00AtanShifted_exact : atanS q11EdgeS005G031082F00AtanReduced = q11EdgeS005G031082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G031082F00AtanReduced q11EdgeS005G031082F00AtanRatio q11EdgeS005G031082F00AtanIndex q11EdgeS005G031082F00AtanSeries q11EdgeS005G031082F00AtanShifted
    q11EdgeS005G031082F00AtanIndex_exact q11EdgeS005G031082F00AtanRatio_exact q11EdgeS005G031082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082F00AtanSeries.lo = N3.frac (47007429953788426172672627139843791528900990147094635437520111119625152555158113399787310902015738256497434038147420834277007664597853857156355267925838765) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a88e20a0981bbb4b
  have hBridge9 : q11EdgeS005G031082F00AtanSeries.hi = N3.frac (47007429954443151343168490557681918428235232111086524226454532197436609723707872858006071639632489024577070742085791075625839554606645066422409287172158547) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_186842ceb4cfe85e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((643501108793284386802 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (47007429953788426172672627139843791528900990147094635437520111119625152555158113399787310902015738256497434038147420834277007664597853857156355267925838765 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (127710700335566626085248718637000177037319197016938591985586851615472737028115948747345796120958720008855869069702282054852930707052138833091814597558579834192372890419857 : Int) * 1000000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G031082F00AtanSeries.lo) = N3.frac (127710700335566626085248718637000177037319197016938591985586851615472737028115948747345796120958720008855869069702282054852930707052138833091814597558579834192372890419857) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((643501108793284386803 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (47007429954443151343168490557681918428235232111086524226454532197436609723707872858006071639632489024577070742085791075625839554606645066422409287172158547 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (127710700335878823375115652222188611277589556373956929074772373741089880533479828837543843108378537747873908617745094128537276735799340555537346577445845058422455658003823 : Int) * 1000000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G031082F00AtanSeries.hi) = N3.frac (127710700335878823375115652222188611277589556373956929074772373741089880533479828837543843108378537747873908617745094128537276735799340555537346577445845058422455658003823) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G031082F00AtanShifted.lo = N3.frac (127710700335566626085248718637000177037319197016938591985586851615472737028115948747345796120958720008855869069702282054852930707052138833091814597558579834192372890419857) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e9a45bd17ac68de
  have hBridge21 : q11EdgeS005G031082F00AtanShifted.hi = N3.frac (127710700335878823375115652222188611277589556373956929074772373741089880533479828837543843108378537747873908617745094128537276735799340555537346577445845058422455658003823) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5be6a1f5df8c06ac
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (127710700335566626085248718637000177037319197016938591985586851615472737028115948747345796120958720008855869069702282054852930707052138833091814597558579834192372890419857 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (127710700335566626085248718637000177037319197016938591985586851615472737028115948747345796120958720008855869069702282054852930707052138833091814597558579834192372890419857 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G031082F00AtanSeries.lo) = q11EdgeS005G031082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (127710700335878823375115652222188611277589556373956929074772373741089880533479828837543843108378537747873908617745094128537276735799340555537346577445845058422455658003823 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (127710700335878823375115652222188611277589556373956929074772373741089880533479828837543843108378537747873908617745094128537276735799340555537346577445845058422455658003823 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G031082F00AtanSeries.hi) = q11EdgeS005G031082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G031082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_961bbc1f81a29048 : q11EdgeS005G031082F00AtanPositive.lo = N3.frac (127710700335566626085248718637000177037319197016938591985586851615472737028115948747345796120958720008855869069702282054852930707052138833091814597558579834192372890419857) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b460e9e05a958d4 : q11EdgeS005G031082F00AtanPositive.hi = N3.frac (127710700335878823375115652222188611277589556373956929074772373741089880533479828837543843108378537747873908617745094128537276735799340555537346577445845058422455658003823) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F00AtanPositive_exact : atanP q11EdgeS005G031082F00AtanMagnitude = q11EdgeS005G031082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082F00AtanMagnitude q11EdgeS005G031082F00AtanReduced q11EdgeS005G031082F00AtanShifted q11EdgeS005G031082F00AtanPositive
    q11EdgeS005G031082F00AtanReduced_exact q11EdgeS005G031082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F00AtanMagnitude = N3.frac (209206511232694095861) (211271702365625000000) := by simp only [q11EdgeS005G031082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (209206511232694095861 : Int) * 1 ≤ (1 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G031082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082F00AtanShifted.lo = N3.frac (127710700335566626085248718637000177037319197016938591985586851615472737028115948747345796120958720008855869069702282054852930707052138833091814597558579834192372890419857) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e9a45bd17ac68de
  have hBridge10 : q11EdgeS005G031082F00AtanShifted.hi = N3.frac (127710700335878823375115652222188611277589556373956929074772373741089880533479828837543843108378537747873908617745094128537276735799340555537346577445845058422455658003823) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5be6a1f5df8c06ac
  have hBridge11 : q11EdgeS005G031082F00AtanPositive.lo = N3.frac (127710700335566626085248718637000177037319197016938591985586851615472737028115948747345796120958720008855869069702282054852930707052138833091814597558579834192372890419857) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_961bbc1f81a29048
  have hBridge12 : q11EdgeS005G031082F00AtanPositive.hi = N3.frac (127710700335878823375115652222188611277589556373956929074772373741089880533479828837543843108378537747873908617745094128537276735799340555537346577445845058422455658003823) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b460e9e05a958d4
  have hInt13 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt14 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt15 : (127710700335566626085248718637000177037319197016938591985586851615472737028115948747345796120958720008855869069702282054852930707052138833091814597558579834192372890419857 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (127710700335566626085248718637000177037319197016938591985586851615472737028115948747345796120958720008855869069702282054852930707052138833091814597558579834192372890419857 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G031082F00AtanShifted.lo = q11EdgeS005G031082F00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt19 : (127710700335878823375115652222188611277589556373956929074772373741089880533479828837543843108378537747873908617745094128537276735799340555537346577445845058422455658003823 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (127710700335878823375115652222188611277589556373956929074772373741089880533479828837543843108378537747873908617745094128537276735799340555537346577445845058422455658003823 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G031082F00AtanShifted.hi = q11EdgeS005G031082F00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G031082F00AtanValue_exact : atanI q11EdgeS005G031082F00AtanArgument = q11EdgeS005G031082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G031082F00AtanArgument q11EdgeS005G031082F00AtanMagnitude q11EdgeS005G031082F00AtanPositive q11EdgeS005G031082F00AtanValue
    q11EdgeS005G031082F00AtanMagnitude_exact q11EdgeS005G031082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F00AtanArgument = N3.frac (209206511232694095861) (211271702365625000000) := by simp only [q11EdgeS005G031082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211271702365625000000 ≤ (209206511232694095861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G031082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082F00AtanPositive.lo = N3.frac (127710700335566626085248718637000177037319197016938591985586851615472737028115948747345796120958720008855869069702282054852930707052138833091814597558579834192372890419857) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_961bbc1f81a29048
  have hBridge10 : q11EdgeS005G031082F00AtanPositive.hi = N3.frac (127710700335878823375115652222188611277589556373956929074772373741089880533479828837543843108378537747873908617745094128537276735799340555537346577445845058422455658003823) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b460e9e05a958d4
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (858154172761 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) ≤ (127710700335566626085248718637000177037319197016938591985586851615472737028115948747345796120958720008855869069702282054852930707052138833091814597558579834192372890419857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7766093679359614941562052028418196386370044335680935029319373273084050384328695685538654251776502279998835260335540086090302750132012720013424426328099069511046143148032 rfl
  have hInt13 : (127710700335566626085248718637000177037319197016938591985586851615472737028115948747345796120958720008855869069702282054852930707052138833091814597558579834192372890419857 : Int) * 1099511627776 < ((858154172761 : Int)+1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 155863478334003433858535748368420408695748475910246192814114197922639434677648139058687310446399492880314653161324109459597498343073562042601081438887900930488953856851967 rfl
  have hBridge14 : (rdn q11EdgeS005G031082F00AtanPositive.lo) = N3.frac (858154172761) 1099511627776 := root129_rdn_cert (858154172761 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((858154172764 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (127710700335878823375115652222188611277589556373956929074772373741089880533479828837543843108378537747873908617745094128537276735799340555537346577445845058422455658003823 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23771500021481374029585346443137693181837546654873797732221235035663465429307371551183521364389123256267516490157596672591756414838685898895492362152039202964589560987647 rfl
  have hInt17 : (127710700335878823375115652222188611277589556373956929074772373741089880533479828837543843108378537747873908617745094128537276735799340555537346577445845058422455658003823 : Int) * 1099511627776 ≤ (858154172764 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 139858071991881674770512453953700911900280973591053330111212336160060019632669463193042443333786871904045971931502052873096044678366888863719013503063960797035410439012352 rfl
  have hBridge18 : (rup q11EdgeS005G031082F00AtanPositive.hi) = N3.frac (858154172764) 1099511627776 := root129_rup_cert (858154172764 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G031082F00AtanValue.lo = N3.frac (858154172761) (1099511627776) := by simp only [q11EdgeS005G031082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G031082F00AtanValue.hi = N3.frac (214538543191) (274877906944) := by simp only [q11EdgeS005G031082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (858154172761 : Int) * 1099511627776 = (858154172761 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G031082F00AtanPositive.lo) = q11EdgeS005G031082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (858154172764 : Int) * 274877906944 = (214538543191 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G031082F00AtanPositive.hi) = q11EdgeS005G031082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G031082F00 : EV := ⟨⟨((-322305041077 : Rat) / 1099511627776), ((-161152520537 : Rat) / 549755813888)⟩, ⟨((-937183625159 : Rat) / 2199023255552), ((-937183625157 : Rat) / 2199023255552)⟩, ⟨((858154172761 : Rat) / 1099511627776), ((214538543191 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G031082F00AtU_exact : edge q11EdgeS005G031082F00U q11EdgeS005G031082Y = q11EdgeS005G031082F00 := by
  refine q11Edge082_exact q11EdgeS005G031082F00U q11EdgeS005G031082Y q11EdgeS005G031082F00LogArgument q11EdgeS005G031082F00AtanArgument q11EdgeS005G031082F00LogValue q11EdgeS005G031082F00AtanValue q11EdgeS005G031082F00
    q11EdgeS005G031082F00LogArgument_exact q11EdgeS005G031082F00AtanArgument_exact q11EdgeS005G031082F00LogValue_exact q11EdgeS005G031082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F00U = N3.frac (209206511232694095861) (455325664616049445000) := by simp only [q11EdgeS005G031082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (455325664616049445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 455325664616049445000 ≤ (209206511232694095861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G031082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91065132923209889 ≤ (42254340473125000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G031082F00LogValue.lo = N3.frac (-937183625159) (1099511627776) := by simp only [q11EdgeS005G031082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G031082F00LogValue.hi = N3.frac (-937183625157) (1099511627776) := by simp only [q11EdgeS005G031082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-937183625159 : Int) * (2199023255552 : Int) = (-937183625159 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F00LogValue.lo) = N3.frac (-937183625159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-937183625157 : Int) * (2199023255552 : Int) = (-937183625157 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F00LogValue.hi) = N3.frac (-937183625157) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G031082F00AtanValue.lo = N3.frac (858154172761) (1099511627776) := by simp only [q11EdgeS005G031082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G031082F00AtanValue.hi = N3.frac (214538543191) (274877906944) := by simp only [q11EdgeS005G031082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-937183625159 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3136206880711 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F00LogValue.lo) - (1 : Rat)) = N3.frac (-3136206880711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (209206511232694095861 : Int) * (-3136206880711 : Int) * (1001271725340363142652902768640000 : Int) = (-656114900017518333861093225837171 : Int) * 455325664616049445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F00LogValue.lo) - (1 : Rat))) = N3.frac (-656114900017518333861093225837171) (1001271725340363142652902768640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42254340473125000 : Int) * (858154172761 : Int) * (12515896566754539283161284608 : Int) = (4532592324284528215943515625 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G031082Y * q11EdgeS005G031082F00AtanValue.lo) = N3.frac (4532592324284528215943515625) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-656114900017518333861093225837171 : Int) * 12515896566754539283161284608 + (4532592324284528215943515625 : Int) * 1001271725340363142652902768640000) * (1001271725340363142652902768640000 : Int) = (-293507514074756076585611975837171 : Int) * 1001271725340363142652902768640000 * 12515896566754539283161284608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F00AtanValue.lo)) = N3.frac (-293507514074756076585611975837171) (1001271725340363142652902768640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-937183625157 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-3136206880709 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F00LogValue.hi) - (1 : Rat)) = N3.frac (-3136206880709) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (209206511232694095861 : Int) * (-3136206880709 : Int) * (1001271725340363142652902768640000 : Int) = (-656114900017099920838627837645449 : Int) * 455325664616049445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F00LogValue.hi) - (1 : Rat))) = N3.frac (-656114900017099920838627837645449) (1001271725340363142652902768640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3128974141688634820790321152 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (42254340473125000 : Int) * (214538543191 : Int) * (3128974141688634820790321152 : Int) = (1133148081075093398405234375 : Int) * 91065132923209889 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G031082Y * q11EdgeS005G031082F00AtanValue.hi) = N3.frac (1133148081075093398405234375) (3128974141688634820790321152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3128974141688634820790321152 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1001271725340363142652902768640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-656114900017099920838627837645449 : Int) * 3128974141688634820790321152 + (1133148081075093398405234375 : Int) * 1001271725340363142652902768640000) * (1001271725340363142652902768640000 : Int) = (-293507514073070033348952837645449 : Int) * 1001271725340363142652902768640000 * 3128974141688634820790321152 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F00AtanValue.hi)) = N3.frac (-293507514073070033348952837645449) (1001271725340363142652902768640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1001271725340363142652902768640000 : Nat) := by decide +kernel
  have hInt79 : (-322305041077 : Int) * 1001271725340363142652902768640000 ≤ (-293507514074756076585611975837171 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-293507514074756076585611975837171 : Int) * 1099511627776 < ((-322305041077 : Int)+1) * 1001271725340363142652902768640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F00AtanValue.lo))) = N3.frac (-322305041077) 1099511627776 := root129_rdn_cert (-322305041077 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1001271725340363142652902768640000 : Nat) := by decide +kernel
  have hInt83 : ((-322305041074 : Int)-1) * 1001271725340363142652902768640000 < (-293507514073070033348952837645449 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-293507514073070033348952837645449 : Int) * 1099511627776 ≤ (-322305041074 : Int) * 1001271725340363142652902768640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F00AtanValue.hi))) = N3.frac (-322305041074) 1099511627776 := root129_rup_cert (-322305041074 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G031082F00.g.lo = N3.frac (-322305041077) (1099511627776) := by simp only [q11EdgeS005G031082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-322305041077 : Int) * 1099511627776 = (-322305041077 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F00AtanValue.lo))) = q11EdgeS005G031082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G031082F00.g.hi = N3.frac (-161152520537) (549755813888) := by simp only [q11EdgeS005G031082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-322305041074 : Int) * 549755813888 = (-161152520537 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F00AtanValue.hi))) = q11EdgeS005G031082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G031082F00.l.lo = N3.frac (-937183625159) (2199023255552) := by simp only [q11EdgeS005G031082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-937183625159 : Int) * 2199023255552 = (-937183625159 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F00LogValue.lo) = q11EdgeS005G031082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G031082F00.l.hi = N3.frac (-937183625157) (2199023255552) := by simp only [q11EdgeS005G031082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-937183625157 : Int) * 2199023255552 = (-937183625157 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F00LogValue.hi) = q11EdgeS005G031082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G031082F00.a.lo = N3.frac (858154172761) (1099511627776) := by simp only [q11EdgeS005G031082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (858154172761 : Int) * 1099511627776 = (858154172761 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G031082F00AtanValue.lo = q11EdgeS005G031082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G031082F00.a.hi = N3.frac (214538543191) (274877906944) := by simp only [q11EdgeS005G031082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (214538543191 : Int) * 274877906944 = (214538543191 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G031082F00AtanValue.hi = q11EdgeS005G031082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G031082F00_exact : edge (q11EdgeS005G031082X + frequencyEdge 0) q11EdgeS005G031082Y = q11EdgeS005G031082F00 := by
  rw [q11EdgeS005G031082F00U_exact]
  exact q11EdgeS005G031082F00AtU_exact

end Li2Lean.P0.Q11Data
end
