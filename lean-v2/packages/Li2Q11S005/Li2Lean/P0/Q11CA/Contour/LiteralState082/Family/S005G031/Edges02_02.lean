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

def q11EdgeS005G031082P02U : Rat := ((-246119153383355349139 : Rat) / 455325664616049445000)
def q11EdgeS005G031082P02LogArgument : Rat := ((105210369882608833024362882872484588041321 : Rat) / 207321460858047141582429878684808025000000)
def q11EdgeS005G031082P02AtanArgument : Rat := ((-246119153383355349139 : Rat) / 211271702365625000000)
theorem q11EdgeS005G031082P02U_exact : q11EdgeS005G031082X - pinnedEdge 2 = q11EdgeS005G031082P02U := by
  have hBridge1 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-18456321075330626639 : Int) * 32 - (16 : Int) * 455325664616049445000) * (455325664616049445000 : Int) = (-246119153383355349139 : Int) * 455325664616049445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082X - pinnedEdge 2) = N3.frac (-246119153383355349139) (455325664616049445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G031082P02U = N3.frac (-246119153383355349139) (455325664616049445000) := by simp only [q11EdgeS005G031082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-246119153383355349139 : Int) * 455325664616049445000 = (-246119153383355349139 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G031082X - pinnedEdge 2) = q11EdgeS005G031082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G031082P02LogArgument_exact : q11EdgeS005G031082P02U ^ 2 + q11EdgeS005G031082Y ^ 2 = q11EdgeS005G031082P02LogArgument := by
  have hBridge1 : q11EdgeS005G031082P02U = N3.frac (-246119153383355349139) (455325664616049445000) := by simp only [q11EdgeS005G031082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-246119153383355349139 : Int) * (-246119153383355349139 : Int) * (207321460858047141582429878684808025000000 : Int) = (60574637662139596803181242247484588041321 : Int) * 455325664616049445000 * 455325664616049445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P02U * q11EdgeS005G031082P02U) = N3.frac (60574637662139596803181242247484588041321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P02U ^ 2) = (q11EdgeS005G031082P02U * q11EdgeS005G031082P02U) := pow_two q11EdgeS005G031082P02U
  have hBridge8 : (q11EdgeS005G031082P02U ^ 2) = N3.frac (60574637662139596803181242247484588041321) (207321460858047141582429878684808025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((60574637662139596803181242247484588041321 : Int) * 8292858434321885663297195147392321 + (1785429288818769448847265625000000 : Int) * 207321460858047141582429878684808025000000) * (207321460858047141582429878684808025000000 : Int) = (105210369882608833024362882872484588041321 : Int) * 207321460858047141582429878684808025000000 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G031082P02U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = N3.frac (105210369882608833024362882872484588041321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082P02LogArgument = N3.frac (105210369882608833024362882872484588041321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (105210369882608833024362882872484588041321 : Int) * 207321460858047141582429878684808025000000 = (105210369882608833024362882872484588041321 : Int) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G031082P02U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = q11EdgeS005G031082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G031082P02AtanArgument_exact : q11EdgeS005G031082P02U / q11EdgeS005G031082Y = q11EdgeS005G031082P02AtanArgument := by
  have hBridge1 : q11EdgeS005G031082P02U = N3.frac (-246119153383355349139) (455325664616049445000) := by simp only [q11EdgeS005G031082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42254340473125000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-246119153383355349139 : Int) * 91065132923209889 * (211271702365625000000 : Int) = (-246119153383355349139 : Int) * 455325664616049445000 * (42254340473125000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P02U / q11EdgeS005G031082Y) = N3.frac (-246119153383355349139) (211271702365625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G031082P02AtanArgument = N3.frac (-246119153383355349139) (211271702365625000000) := by simp only [q11EdgeS005G031082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-246119153383355349139 : Int) * 211271702365625000000 = (-246119153383355349139 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P02U / q11EdgeS005G031082Y) = q11EdgeS005G031082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G031082P02LogK : Int := -1
def q11EdgeS005G031082P02LogDown : Rat := ((139493548533 : Rat) / 137438953472)
def q11EdgeS005G031082P02LogUp : Rat := ((1115948388265 : Rat) / 1099511627776)
def q11EdgeS005G031082P02LogY : Rat := ((2054595061 : Rat) / 276932502005)
theorem q11EdgeS005G031082P02LogK_exact : logRed q11EdgeS005G031082P02LogArgument = q11EdgeS005G031082P02LogK := by
  have hBridge1 : q11EdgeS005G031082P02LogArgument = N3.frac (105210369882608833024362882872484588041321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (207321460858047141582429878684808025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-20458869974624932640171584929934360106919 : Int) * 105210369882608833024362882872484588041321 + (10382356310349820988080626105710378629054 : Int) * 207321460858047141582429878684808025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G031082P02LogArgument.num = (105210369882608833024362882872484588041321 : Int) ∧ q11EdgeS005G031082P02LogArgument.den = (207321460858047141582429878684808025000000 : Nat) := N3.canonical hInt2 (-20458869974624932640171584929934360106919) (10382356310349820988080626105710378629054) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 105210369882608833024362882872484588041321 := by decide +kernel
  have hInt6 : (105210369882608833024362882872484588041321 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 105210369882608833024362882872484588041321 = 136 := N3.log2 hInt5 hInt6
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
  have hInt22 : (105210369882608833024362882872484588041321 : Int) * 2 * (103660730429023570791214939342404012500000 : Int) = (105210369882608833024362882872484588041321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G031082P02LogArgument / pow2z (-1 : Int)) = N3.frac (105210369882608833024362882872484588041321) (103660730429023570791214939342404012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt42 : (105210369882608833024362882872484588041321 : Int) * 3 ≤ (4 : Int) * 103660730429023570791214939342404012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G031082P02LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (103660730429023570791214939342404012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 103660730429023570791214939342404012500000 ≤ (105210369882608833024362882872484588041321 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G031082P02LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (136 : Int) - 137 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G031082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G031082P02LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 105210369882608833024362882872484588041321 : Int) - (Nat.log2 207321460858047141582429878684808025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G031082P02LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G031082P02LogDown_exact : rdn (q11EdgeS005G031082P02LogArgument / pow2z q11EdgeS005G031082P02LogK) = q11EdgeS005G031082P02LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G031082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G031082P02LogK]
  have hBridge9 : pow2z q11EdgeS005G031082P02LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G031082P02LogArgument = N3.frac (105210369882608833024362882872484588041321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (103660730429023570791214939342404012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (105210369882608833024362882872484588041321 : Int) * 2 * (103660730429023570791214939342404012500000 : Int) = (105210369882608833024362882872484588041321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082P02LogArgument / pow2z q11EdgeS005G031082P02LogK) = N3.frac (105210369882608833024362882872484588041321) (103660730429023570791214939342404012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (103660730429023570791214939342404012500000 : Nat) := by decide +kernel
  have hInt18 : (1115948388264 : Int) * 103660730429023570791214939342404012500000 ≤ (105210369882608833024362882872484588041321 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (105210369882608833024362882872484588041321 : Int) * 1099511627776 < ((1115948388264 : Int)+1) * 103660730429023570791214939342404012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G031082P02LogArgument / pow2z q11EdgeS005G031082P02LogK)) = N3.frac (1115948388264) 1099511627776 := root129_rdn_cert (1115948388264 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082P02LogDown = N3.frac (139493548533) (137438953472) := by simp only [q11EdgeS005G031082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1115948388264 : Int) * 137438953472 = (139493548533 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G031082P02LogArgument / pow2z q11EdgeS005G031082P02LogK)) = q11EdgeS005G031082P02LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G031082P02LogUp_exact : rup (q11EdgeS005G031082P02LogArgument / pow2z q11EdgeS005G031082P02LogK) = q11EdgeS005G031082P02LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G031082P02LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G031082P02LogK]
  have hBridge16 : pow2z q11EdgeS005G031082P02LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G031082P02LogArgument = N3.frac (105210369882608833024362882872484588041321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (103660730429023570791214939342404012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (105210369882608833024362882872484588041321 : Int) * 2 * (103660730429023570791214939342404012500000 : Int) = (105210369882608833024362882872484588041321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G031082P02LogArgument / pow2z q11EdgeS005G031082P02LogK) = N3.frac (105210369882608833024362882872484588041321) (103660730429023570791214939342404012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (103660730429023570791214939342404012500000 : Nat) := by decide +kernel
  have hInt25 : ((1115948388265 : Int)-1) * 103660730429023570791214939342404012500000 < (105210369882608833024362882872484588041321 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (105210369882608833024362882872484588041321 : Int) * 1099511627776 ≤ (1115948388265 : Int) * 103660730429023570791214939342404012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G031082P02LogArgument / pow2z q11EdgeS005G031082P02LogK)) = N3.frac (1115948388265) 1099511627776 := root129_rup_cert (1115948388265 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G031082P02LogUp = N3.frac (1115948388265) (1099511627776) := by simp only [q11EdgeS005G031082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1115948388265 : Int) * 1099511627776 = (1115948388265 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G031082P02LogArgument / pow2z q11EdgeS005G031082P02LogK)) = q11EdgeS005G031082P02LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G031082P02LogY_exact : logCoordinate q11EdgeS005G031082P02LogDown = q11EdgeS005G031082P02LogY := by
  have hBridge1 : q11EdgeS005G031082P02LogDown = N3.frac (139493548533) (137438953472) := by simp only [q11EdgeS005G031082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((139493548533 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (2054595061 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082P02LogDown - (1 : Rat)) = N3.frac (2054595061) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((139493548533 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (276932502005 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P02LogDown + (1 : Rat)) = N3.frac (276932502005) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2054595061 : Int) * 137438953472 * (276932502005 : Int) = (2054595061 : Int) * 137438953472 * (276932502005 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G031082P02LogDown - (1 : Rat)) / (q11EdgeS005G031082P02LogDown + (1 : Rat))) = N3.frac (2054595061) (276932502005) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G031082P02LogDown = ((q11EdgeS005G031082P02LogDown - (1 : Rat)) / (q11EdgeS005G031082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G031082P02LogDown = N3.frac (2054595061) (276932502005) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G031082P02LogY = N3.frac (2054595061) (276932502005) := by simp only [q11EdgeS005G031082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2054595061 : Int) * 276932502005 = (2054595061 : Int) * 276932502005 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G031082P02LogDown = q11EdgeS005G031082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G031082P02LogH0 : Rat := ((1838571388535320496694087952183165667988878339629040183238787310027856643178602917230645794266157401933707114668149788 : Rat) / 1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125)
def q11EdgeS005G031082P02LogH1 : Rat := ((7991305960246529696494624570849235235310272573333394616778683370761968529521086894846601830503 : Rat) / 23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125)
def q11EdgeS005G031082P02LogH2 : Rat := ((62520707254532346409048017631237305051636436002640507450821713696531168 : Rat) / 312591245703657486345927981588468109527657482739080185520340185373328125)
def q11EdgeS005G031082P02LogH3 : Rat := ((582303640850240313058189588529187874570741742783 : Rat) / 4075950980635559807502483883303411277407743433125)
def q11EdgeS005G031082P02LogH4 : Rat := ((843645709582024789563764 : Rat) / 7592469456008183572982475)
def q11EdgeS005G031082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P02LogP1 : Rat := ((4221360864685593721 : Rat) / 76691610666749329020025)
def q11EdgeS005G031082P02LogP2 : Rat := ((17819887549899103501337108638274625841 : Rat) / 5881603146660259462485546729153551626851000625)
def q11EdgeS005G031082P02LogP3 : Rat := ((75224175916242125682366741620574674796136430374213944361 : Rat) / 451069618619996372793546870979030461078870826463319171025021912515625)
def q11EdgeS005G031082P02LogP4 : Rat := ((317548392291049073979287281255817347848232867038215711212513648468544957281 : Rat) / 34593255574803865579898463801240781419689849749755377774972169449800000186115734563750390625)
def q11EdgeS005G031082P02LogP5 : Rat := ((1340486355861263042267992125329331968622954204881260710289659661361817871707400939502066832601 : Rat) / 2653012488238213828664713450332819560579647394600558384410338667141034606545782331551451235609804507345742197265625)
def q11EdgeS005G031082P02LogP6 : Rat := ((5658676642277741848904333246633718084012249907362458148734751291890861662578043827159034207606418614217603698321 : Rat) / 203463800841988978459137062192367858846038847461691592506555737936093589668568789805913188433470170961977667840273895199689591015869140625)
theorem q11EdgeS005G031082P02LogH6_exact : hsum (q11EdgeS005G031082P02LogY ^ 2) 6 0 = q11EdgeS005G031082P02LogH6 := by
  have hBridge1 : q11EdgeS005G031082P02LogY = N3.frac (2054595061) (276932502005) := by simp only [q11EdgeS005G031082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2054595061 : Int) * (2054595061 : Int) * (76691610666749329020025 : Int) = (4221360864685593721 : Int) * 276932502005 * 276932502005 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) = N3.frac (4221360864685593721) (76691610666749329020025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P02LogY ^ 2) = (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) := pow_two q11EdgeS005G031082P02LogY
  have hBridge8 : (q11EdgeS005G031082P02LogY ^ 2) = N3.frac (4221360864685593721) (76691610666749329020025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G031082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G031082P02LogH5_exact : hsum (q11EdgeS005G031082P02LogY ^ 2) 5 1 = q11EdgeS005G031082P02LogH5 := by
  have hBridge1 : q11EdgeS005G031082P02LogY = N3.frac (2054595061) (276932502005) := by simp only [q11EdgeS005G031082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2054595061 : Int) * (2054595061 : Int) * (76691610666749329020025 : Int) = (4221360864685593721 : Int) * 276932502005 * 276932502005 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) = N3.frac (4221360864685593721) (76691610666749329020025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P02LogY ^ 2) = (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) := pow_two q11EdgeS005G031082P02LogY
  have hBridge8 : (q11EdgeS005G031082P02LogY ^ 2) = N3.frac (4221360864685593721) (76691610666749329020025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4221360864685593721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 76691610666749329020025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH6)) = q11EdgeS005G031082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P02LogY ^ 2) 5 0 q11EdgeS005G031082P02LogH6 q11EdgeS005G031082P02LogH5 q11EdgeS005G031082P02LogH6_exact hBridge32
theorem q11EdgeS005G031082P02LogH4_exact : hsum (q11EdgeS005G031082P02LogY ^ 2) 4 2 = q11EdgeS005G031082P02LogH4 := by
  have hBridge1 : q11EdgeS005G031082P02LogY = N3.frac (2054595061) (276932502005) := by simp only [q11EdgeS005G031082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2054595061 : Int) * (2054595061 : Int) * (76691610666749329020025 : Int) = (4221360864685593721 : Int) * 276932502005 * 276932502005 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) = N3.frac (4221360864685593721) (76691610666749329020025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P02LogY ^ 2) = (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) := pow_two q11EdgeS005G031082P02LogY
  have hBridge8 : (q11EdgeS005G031082P02LogY ^ 2) = N3.frac (4221360864685593721) (76691610666749329020025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P02LogH4 = N3.frac (843645709582024789563764) (7592469456008183572982475) := by simp only [q11EdgeS005G031082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (843607717334242619220275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4221360864685593721 : Int) * (1 : Int) * (843607717334242619220275 : Int) = (4221360864685593721 : Int) * 76691610666749329020025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH5) = N3.frac (4221360864685593721) (843607717334242619220275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (843607717334242619220275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7592469456008183572982475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 843607717334242619220275 + (4221360864685593721 : Int) * 9) * (7592469456008183572982475 : Int) = (843645709582024789563764 : Int) * 9 * 843607717334242619220275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH5)) = N3.frac (843645709582024789563764) (7592469456008183572982475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7592469456008183572982475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7592469456008183572982475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (843645709582024789563764 : Int) * 7592469456008183572982475 = (843645709582024789563764 : Int) * 7592469456008183572982475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH5)) = q11EdgeS005G031082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P02LogY ^ 2) 4 1 q11EdgeS005G031082P02LogH5 q11EdgeS005G031082P02LogH4 q11EdgeS005G031082P02LogH5_exact hBridge32
theorem q11EdgeS005G031082P02LogH3_exact : hsum (q11EdgeS005G031082P02LogY ^ 2) 3 3 = q11EdgeS005G031082P02LogH3 := by
  have hBridge1 : q11EdgeS005G031082P02LogY = N3.frac (2054595061) (276932502005) := by simp only [q11EdgeS005G031082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2054595061 : Int) * (2054595061 : Int) * (76691610666749329020025 : Int) = (4221360864685593721 : Int) * 276932502005 * 276932502005 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) = N3.frac (4221360864685593721) (76691610666749329020025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P02LogY ^ 2) = (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) := pow_two q11EdgeS005G031082P02LogY
  have hBridge8 : (q11EdgeS005G031082P02LogY ^ 2) = N3.frac (4221360864685593721) (76691610666749329020025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P02LogH3 = N3.frac (582303640850240313058189588529187874570741742783) (4075950980635559807502483883303411277407743433125) := by simp only [q11EdgeS005G031082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P02LogH4 = N3.frac (843645709582024789563764) (7592469456008183572982475) := by simp only [q11EdgeS005G031082P02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7592469456008183572982475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (582278711519365686786069126186201611058249061875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4221360864685593721 : Int) * (843645709582024789563764 : Int) * (582278711519365686786069126186201611058249061875 : Int) = (3561332982089467445780334712323358927525844 : Int) * 76691610666749329020025 * 7592469456008183572982475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH4) = N3.frac (3561332982089467445780334712323358927525844) (582278711519365686786069126186201611058249061875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (582278711519365686786069126186201611058249061875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4075950980635559807502483883303411277407743433125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 582278711519365686786069126186201611058249061875 + (3561332982089467445780334712323358927525844 : Int) * 7) * (4075950980635559807502483883303411277407743433125 : Int) = (582303640850240313058189588529187874570741742783 : Int) * 7 * 582278711519365686786069126186201611058249061875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH4)) = N3.frac (582303640850240313058189588529187874570741742783) (4075950980635559807502483883303411277407743433125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4075950980635559807502483883303411277407743433125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4075950980635559807502483883303411277407743433125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (582303640850240313058189588529187874570741742783 : Int) * 4075950980635559807502483883303411277407743433125 = (582303640850240313058189588529187874570741742783 : Int) * 4075950980635559807502483883303411277407743433125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH4)) = q11EdgeS005G031082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P02LogY ^ 2) 3 2 q11EdgeS005G031082P02LogH4 q11EdgeS005G031082P02LogH3 q11EdgeS005G031082P02LogH4_exact hBridge32
theorem q11EdgeS005G031082P02LogH2_exact : hsum (q11EdgeS005G031082P02LogY ^ 2) 2 4 = q11EdgeS005G031082P02LogH2 := by
  have hBridge1 : q11EdgeS005G031082P02LogY = N3.frac (2054595061) (276932502005) := by simp only [q11EdgeS005G031082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2054595061 : Int) * (2054595061 : Int) * (76691610666749329020025 : Int) = (4221360864685593721 : Int) * 276932502005 * 276932502005 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) = N3.frac (4221360864685593721) (76691610666749329020025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P02LogY ^ 2) = (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) := pow_two q11EdgeS005G031082P02LogY
  have hBridge8 : (q11EdgeS005G031082P02LogY ^ 2) = N3.frac (4221360864685593721) (76691610666749329020025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P02LogH2 = N3.frac (62520707254532346409048017631237305051636436002640507450821713696531168) (312591245703657486345927981588468109527657482739080185520340185373328125) := by simp only [q11EdgeS005G031082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P02LogH3 = N3.frac (582303640850240313058189588529187874570741742783) (4075950980635559807502483883303411277407743433125) := by simp only [q11EdgeS005G031082P02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4075950980635559807502483883303411277407743433125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (312591245703657486345927981588468109527657482739080185520340185373328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4221360864685593721 : Int) * (582303640850240313058189588529187874570741742783 : Int) * (312591245703657486345927981588468109527657482739080185520340185373328125 : Int) = (2458113800849139862421313543683146104939454824470346753676621865543 : Int) * 76691610666749329020025 * 4075950980635559807502483883303411277407743433125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH3) = N3.frac (2458113800849139862421313543683146104939454824470346753676621865543) (312591245703657486345927981588468109527657482739080185520340185373328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (312591245703657486345927981588468109527657482739080185520340185373328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (312591245703657486345927981588468109527657482739080185520340185373328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 312591245703657486345927981588468109527657482739080185520340185373328125 + (2458113800849139862421313543683146104939454824470346753676621865543 : Int) * 5) * (312591245703657486345927981588468109527657482739080185520340185373328125 : Int) = (62520707254532346409048017631237305051636436002640507450821713696531168 : Int) * 5 * 312591245703657486345927981588468109527657482739080185520340185373328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH3)) = N3.frac (62520707254532346409048017631237305051636436002640507450821713696531168) (312591245703657486345927981588468109527657482739080185520340185373328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (312591245703657486345927981588468109527657482739080185520340185373328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (312591245703657486345927981588468109527657482739080185520340185373328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (62520707254532346409048017631237305051636436002640507450821713696531168 : Int) * 312591245703657486345927981588468109527657482739080185520340185373328125 = (62520707254532346409048017631237305051636436002640507450821713696531168 : Int) * 312591245703657486345927981588468109527657482739080185520340185373328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH3)) = q11EdgeS005G031082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P02LogY ^ 2) 2 3 q11EdgeS005G031082P02LogH3 q11EdgeS005G031082P02LogH2 q11EdgeS005G031082P02LogH3_exact hBridge32
theorem q11EdgeS005G031082P02LogH1_exact : hsum (q11EdgeS005G031082P02LogY ^ 2) 1 5 = q11EdgeS005G031082P02LogH1 := by
  have hBridge1 : q11EdgeS005G031082P02LogY = N3.frac (2054595061) (276932502005) := by simp only [q11EdgeS005G031082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2054595061 : Int) * (2054595061 : Int) * (76691610666749329020025 : Int) = (4221360864685593721 : Int) * 276932502005 * 276932502005 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) = N3.frac (4221360864685593721) (76691610666749329020025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P02LogY ^ 2) = (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) := pow_two q11EdgeS005G031082P02LogY
  have hBridge8 : (q11EdgeS005G031082P02LogY ^ 2) = N3.frac (4221360864685593721) (76691610666749329020025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P02LogH1 = N3.frac (7991305960246529696494624570849235235310272573333394616778683370761968529521086894846601830503) (23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125) := by simp only [q11EdgeS005G031082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P02LogH2 = N3.frac (62520707254532346409048017631237305051636436002640507450821713696531168) (312591245703657486345927981588468109527657482739080185520340185373328125) := by simp only [q11EdgeS005G031082P02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (312591245703657486345927981588468109527657482739080185520340185373328125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4221360864685593721 : Int) * (62520707254532346409048017631237305051636436002640507450821713696531168 : Int) * (23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125 : Int) = (263922466836747538079432762614727361917281139902350760112227858168486528352210620261596128 : Int) * 76691610666749329020025 * 312591245703657486345927981588468109527657482739080185520340185373328125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH2) = N3.frac (263922466836747538079432762614727361917281139902350760112227858168486528352210620261596128) (23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125 + (263922466836747538079432762614727361917281139902350760112227858168486528352210620261596128 : Int) * 3) * (23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125 : Int) = (7991305960246529696494624570849235235310272573333394616778683370761968529521086894846601830503 : Int) * 3 * 23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH2)) = N3.frac (7991305960246529696494624570849235235310272573333394616778683370761968529521086894846601830503) (23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7991305960246529696494624570849235235310272573333394616778683370761968529521086894846601830503 : Int) * 23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125 = (7991305960246529696494624570849235235310272573333394616778683370761968529521086894846601830503 : Int) * 23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH2)) = q11EdgeS005G031082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P02LogY ^ 2) 1 4 q11EdgeS005G031082P02LogH2 q11EdgeS005G031082P02LogH1 q11EdgeS005G031082P02LogH2_exact hBridge32
theorem q11EdgeS005G031082P02LogH0_exact : hsum (q11EdgeS005G031082P02LogY ^ 2) 0 6 = q11EdgeS005G031082P02LogH0 := by
  have hBridge1 : q11EdgeS005G031082P02LogY = N3.frac (2054595061) (276932502005) := by simp only [q11EdgeS005G031082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2054595061 : Int) * (2054595061 : Int) * (76691610666749329020025 : Int) = (4221360864685593721 : Int) * 276932502005 * 276932502005 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) = N3.frac (4221360864685593721) (76691610666749329020025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P02LogY ^ 2) = (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) := pow_two q11EdgeS005G031082P02LogY
  have hBridge8 : (q11EdgeS005G031082P02LogY ^ 2) = N3.frac (4221360864685593721) (76691610666749329020025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P02LogH0 = N3.frac (1838571388535320496694087952183165667988878339629040183238787310027856643178602917230645794266157401933707114668149788) (1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125) := by simp only [q11EdgeS005G031082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P02LogH1 = N3.frac (7991305960246529696494624570849235235310272573333394616778683370761968529521086894846601830503) (23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125) := by simp only [q11EdgeS005G031082P02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4221360864685593721 : Int) * (7991305960246529696494624570849235235310272573333394616778683370761968529521086894846601830503 : Int) * (1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125 : Int) = (33734186238313429441531102521712507182695170853222842422613699119660842375761465490087988562878343107771963071663 : Int) * 76691610666749329020025 * 23973126113339078846869635414259861523845065876580476798055713428711400128978204052679020703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH1) = N3.frac (33734186238313429441531102521712507182695170853222842422613699119660842375761465490087988562878343107771963071663) (1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125 + (33734186238313429441531102521712507182695170853222842422613699119660842375761465490087988562878343107771963071663 : Int) * 1) * (1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125 : Int) = (1838571388535320496694087952183165667988878339629040183238787310027856643178602917230645794266157401933707114668149788 : Int) * 1 * 1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH1)) = N3.frac (1838571388535320496694087952183165667988878339629040183238787310027856643178602917230645794266157401933707114668149788) (1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1838571388535320496694087952183165667988878339629040183238787310027856643178602917230645794266157401933707114668149788 : Int) * 1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125 = (1838571388535320496694087952183165667988878339629040183238787310027856643178602917230645794266157401933707114668149788 : Int) * 1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P02LogY ^ 2) * q11EdgeS005G031082P02LogH1)) = q11EdgeS005G031082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P02LogY ^ 2) 0 5 q11EdgeS005G031082P02LogH1 q11EdgeS005G031082P02LogH0 q11EdgeS005G031082P02LogH1_exact hBridge32
theorem q11EdgeS005G031082P02LogP0_exact : (q11EdgeS005G031082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P02LogP0 := by
  have hBridge1 : q11EdgeS005G031082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G031082P02LogP1_exact : (q11EdgeS005G031082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P02LogP1 := by
  have hBridge1 : q11EdgeS005G031082P02LogP1 = N3.frac (4221360864685593721) (76691610666749329020025) := by simp only [q11EdgeS005G031082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P02LogY = N3.frac (2054595061) (276932502005) := by simp only [q11EdgeS005G031082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2054595061 : Int) * (2054595061 : Int) * (76691610666749329020025 : Int) = (4221360864685593721 : Int) * 276932502005 * 276932502005 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) = N3.frac (4221360864685593721) (76691610666749329020025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P02LogY ^ 2) = (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) := pow_two q11EdgeS005G031082P02LogY
  have hBridge10 : (q11EdgeS005G031082P02LogY ^ 2) = N3.frac (4221360864685593721) (76691610666749329020025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4221360864685593721 : Int) * (76691610666749329020025 : Int) = (4221360864685593721 : Int) * 1 * 76691610666749329020025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P02LogP0 * (q11EdgeS005G031082P02LogY ^ 2)) = N3.frac (4221360864685593721) (76691610666749329020025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4221360864685593721 : Int) * 76691610666749329020025 = (4221360864685593721 : Int) * 76691610666749329020025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P02LogP0 * (q11EdgeS005G031082P02LogY ^ 2)) = q11EdgeS005G031082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P02LogY ^ 2) 0 q11EdgeS005G031082P02LogP0 q11EdgeS005G031082P02LogP1 q11EdgeS005G031082P02LogP0_exact hBridge19
theorem q11EdgeS005G031082P02LogP2_exact : (q11EdgeS005G031082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P02LogP2 := by
  have hBridge1 : q11EdgeS005G031082P02LogP2 = N3.frac (17819887549899103501337108638274625841) (5881603146660259462485546729153551626851000625) := by simp only [q11EdgeS005G031082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P02LogP1 = N3.frac (4221360864685593721) (76691610666749329020025) := by simp only [q11EdgeS005G031082P02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P02LogY = N3.frac (2054595061) (276932502005) := by simp only [q11EdgeS005G031082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2054595061 : Int) * (2054595061 : Int) * (76691610666749329020025 : Int) = (4221360864685593721 : Int) * 276932502005 * 276932502005 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) = N3.frac (4221360864685593721) (76691610666749329020025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P02LogY ^ 2) = (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) := pow_two q11EdgeS005G031082P02LogY
  have hBridge10 : (q11EdgeS005G031082P02LogY ^ 2) = N3.frac (4221360864685593721) (76691610666749329020025) := hBridge9.trans hBridge8
  have hInt11 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5881603146660259462485546729153551626851000625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4221360864685593721 : Int) * (4221360864685593721 : Int) * (5881603146660259462485546729153551626851000625 : Int) = (17819887549899103501337108638274625841 : Int) * 76691610666749329020025 * 76691610666749329020025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P02LogP1 * (q11EdgeS005G031082P02LogY ^ 2)) = N3.frac (17819887549899103501337108638274625841) (5881603146660259462485546729153551626851000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5881603146660259462485546729153551626851000625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5881603146660259462485546729153551626851000625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17819887549899103501337108638274625841 : Int) * 5881603146660259462485546729153551626851000625 = (17819887549899103501337108638274625841 : Int) * 5881603146660259462485546729153551626851000625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P02LogP1 * (q11EdgeS005G031082P02LogY ^ 2)) = q11EdgeS005G031082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P02LogY ^ 2) 1 q11EdgeS005G031082P02LogP1 q11EdgeS005G031082P02LogP2 q11EdgeS005G031082P02LogP1_exact hBridge19
theorem q11EdgeS005G031082P02LogP3_exact : (q11EdgeS005G031082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P02LogP3 := by
  have hBridge1 : q11EdgeS005G031082P02LogP3 = N3.frac (75224175916242125682366741620574674796136430374213944361) (451069618619996372793546870979030461078870826463319171025021912515625) := by simp only [q11EdgeS005G031082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P02LogP2 = N3.frac (17819887549899103501337108638274625841) (5881603146660259462485546729153551626851000625) := by simp only [q11EdgeS005G031082P02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P02LogY = N3.frac (2054595061) (276932502005) := by simp only [q11EdgeS005G031082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2054595061 : Int) * (2054595061 : Int) * (76691610666749329020025 : Int) = (4221360864685593721 : Int) * 276932502005 * 276932502005 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) = N3.frac (4221360864685593721) (76691610666749329020025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P02LogY ^ 2) = (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) := pow_two q11EdgeS005G031082P02LogY
  have hBridge10 : (q11EdgeS005G031082P02LogY ^ 2) = N3.frac (4221360864685593721) (76691610666749329020025) := hBridge9.trans hBridge8
  have hInt11 : (5881603146660259462485546729153551626851000625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (451069618619996372793546870979030461078870826463319171025021912515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17819887549899103501337108638274625841 : Int) * (4221360864685593721 : Int) * (451069618619996372793546870979030461078870826463319171025021912515625 : Int) = (75224175916242125682366741620574674796136430374213944361 : Int) * 5881603146660259462485546729153551626851000625 * 76691610666749329020025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P02LogP2 * (q11EdgeS005G031082P02LogY ^ 2)) = N3.frac (75224175916242125682366741620574674796136430374213944361) (451069618619996372793546870979030461078870826463319171025021912515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (451069618619996372793546870979030461078870826463319171025021912515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (451069618619996372793546870979030461078870826463319171025021912515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (75224175916242125682366741620574674796136430374213944361 : Int) * 451069618619996372793546870979030461078870826463319171025021912515625 = (75224175916242125682366741620574674796136430374213944361 : Int) * 451069618619996372793546870979030461078870826463319171025021912515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P02LogP2 * (q11EdgeS005G031082P02LogY ^ 2)) = q11EdgeS005G031082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P02LogY ^ 2) 2 q11EdgeS005G031082P02LogP2 q11EdgeS005G031082P02LogP3 q11EdgeS005G031082P02LogP2_exact hBridge19
theorem q11EdgeS005G031082P02LogP4_exact : (q11EdgeS005G031082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P02LogP4 := by
  have hBridge1 : q11EdgeS005G031082P02LogP4 = N3.frac (317548392291049073979287281255817347848232867038215711212513648468544957281) (34593255574803865579898463801240781419689849749755377774972169449800000186115734563750390625) := by simp only [q11EdgeS005G031082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P02LogP3 = N3.frac (75224175916242125682366741620574674796136430374213944361) (451069618619996372793546870979030461078870826463319171025021912515625) := by simp only [q11EdgeS005G031082P02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P02LogY = N3.frac (2054595061) (276932502005) := by simp only [q11EdgeS005G031082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2054595061 : Int) * (2054595061 : Int) * (76691610666749329020025 : Int) = (4221360864685593721 : Int) * 276932502005 * 276932502005 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) = N3.frac (4221360864685593721) (76691610666749329020025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P02LogY ^ 2) = (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) := pow_two q11EdgeS005G031082P02LogY
  have hBridge10 : (q11EdgeS005G031082P02LogY ^ 2) = N3.frac (4221360864685593721) (76691610666749329020025) := hBridge9.trans hBridge8
  have hInt11 : (451069618619996372793546870979030461078870826463319171025021912515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (34593255574803865579898463801240781419689849749755377774972169449800000186115734563750390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (75224175916242125682366741620574674796136430374213944361 : Int) * (4221360864685593721 : Int) * (34593255574803865579898463801240781419689849749755377774972169449800000186115734563750390625 : Int) = (317548392291049073979287281255817347848232867038215711212513648468544957281 : Int) * 451069618619996372793546870979030461078870826463319171025021912515625 * 76691610666749329020025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P02LogP3 * (q11EdgeS005G031082P02LogY ^ 2)) = N3.frac (317548392291049073979287281255817347848232867038215711212513648468544957281) (34593255574803865579898463801240781419689849749755377774972169449800000186115734563750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34593255574803865579898463801240781419689849749755377774972169449800000186115734563750390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (34593255574803865579898463801240781419689849749755377774972169449800000186115734563750390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (317548392291049073979287281255817347848232867038215711212513648468544957281 : Int) * 34593255574803865579898463801240781419689849749755377774972169449800000186115734563750390625 = (317548392291049073979287281255817347848232867038215711212513648468544957281 : Int) * 34593255574803865579898463801240781419689849749755377774972169449800000186115734563750390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P02LogP3 * (q11EdgeS005G031082P02LogY ^ 2)) = q11EdgeS005G031082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P02LogY ^ 2) 3 q11EdgeS005G031082P02LogP3 q11EdgeS005G031082P02LogP4 q11EdgeS005G031082P02LogP3_exact hBridge19
theorem q11EdgeS005G031082P02LogP5_exact : (q11EdgeS005G031082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P02LogP5 := by
  have hBridge1 : q11EdgeS005G031082P02LogP5 = N3.frac (1340486355861263042267992125329331968622954204881260710289659661361817871707400939502066832601) (2653012488238213828664713450332819560579647394600558384410338667141034606545782331551451235609804507345742197265625) := by simp only [q11EdgeS005G031082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P02LogP4 = N3.frac (317548392291049073979287281255817347848232867038215711212513648468544957281) (34593255574803865579898463801240781419689849749755377774972169449800000186115734563750390625) := by simp only [q11EdgeS005G031082P02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P02LogY = N3.frac (2054595061) (276932502005) := by simp only [q11EdgeS005G031082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2054595061 : Int) * (2054595061 : Int) * (76691610666749329020025 : Int) = (4221360864685593721 : Int) * 276932502005 * 276932502005 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) = N3.frac (4221360864685593721) (76691610666749329020025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P02LogY ^ 2) = (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) := pow_two q11EdgeS005G031082P02LogY
  have hBridge10 : (q11EdgeS005G031082P02LogY ^ 2) = N3.frac (4221360864685593721) (76691610666749329020025) := hBridge9.trans hBridge8
  have hInt11 : (34593255574803865579898463801240781419689849749755377774972169449800000186115734563750390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2653012488238213828664713450332819560579647394600558384410338667141034606545782331551451235609804507345742197265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (317548392291049073979287281255817347848232867038215711212513648468544957281 : Int) * (4221360864685593721 : Int) * (2653012488238213828664713450332819560579647394600558384410338667141034606545782331551451235609804507345742197265625 : Int) = (1340486355861263042267992125329331968622954204881260710289659661361817871707400939502066832601 : Int) * 34593255574803865579898463801240781419689849749755377774972169449800000186115734563750390625 * 76691610666749329020025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P02LogP4 * (q11EdgeS005G031082P02LogY ^ 2)) = N3.frac (1340486355861263042267992125329331968622954204881260710289659661361817871707400939502066832601) (2653012488238213828664713450332819560579647394600558384410338667141034606545782331551451235609804507345742197265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2653012488238213828664713450332819560579647394600558384410338667141034606545782331551451235609804507345742197265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2653012488238213828664713450332819560579647394600558384410338667141034606545782331551451235609804507345742197265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1340486355861263042267992125329331968622954204881260710289659661361817871707400939502066832601 : Int) * 2653012488238213828664713450332819560579647394600558384410338667141034606545782331551451235609804507345742197265625 = (1340486355861263042267992125329331968622954204881260710289659661361817871707400939502066832601 : Int) * 2653012488238213828664713450332819560579647394600558384410338667141034606545782331551451235609804507345742197265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P02LogP4 * (q11EdgeS005G031082P02LogY ^ 2)) = q11EdgeS005G031082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P02LogY ^ 2) 4 q11EdgeS005G031082P02LogP4 q11EdgeS005G031082P02LogP5 q11EdgeS005G031082P02LogP4_exact hBridge19
theorem q11EdgeS005G031082P02LogP6_exact : (q11EdgeS005G031082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P02LogP6 := by
  have hBridge1 : q11EdgeS005G031082P02LogP6 = N3.frac (5658676642277741848904333246633718084012249907362458148734751291890861662578043827159034207606418614217603698321) (203463800841988978459137062192367858846038847461691592506555737936093589668568789805913188433470170961977667840273895199689591015869140625) := by simp only [q11EdgeS005G031082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P02LogP5 = N3.frac (1340486355861263042267992125329331968622954204881260710289659661361817871707400939502066832601) (2653012488238213828664713450332819560579647394600558384410338667141034606545782331551451235609804507345742197265625) := by simp only [q11EdgeS005G031082P02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P02LogY = N3.frac (2054595061) (276932502005) := by simp only [q11EdgeS005G031082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2054595061 : Int) * (2054595061 : Int) * (76691610666749329020025 : Int) = (4221360864685593721 : Int) * 276932502005 * 276932502005 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) = N3.frac (4221360864685593721) (76691610666749329020025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P02LogY ^ 2) = (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) := pow_two q11EdgeS005G031082P02LogY
  have hBridge10 : (q11EdgeS005G031082P02LogY ^ 2) = N3.frac (4221360864685593721) (76691610666749329020025) := hBridge9.trans hBridge8
  have hInt11 : (2653012488238213828664713450332819560579647394600558384410338667141034606545782331551451235609804507345742197265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (203463800841988978459137062192367858846038847461691592506555737936093589668568789805913188433470170961977667840273895199689591015869140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1340486355861263042267992125329331968622954204881260710289659661361817871707400939502066832601 : Int) * (4221360864685593721 : Int) * (203463800841988978459137062192367858846038847461691592506555737936093589668568789805913188433470170961977667840273895199689591015869140625 : Int) = (5658676642277741848904333246633718084012249907362458148734751291890861662578043827159034207606418614217603698321 : Int) * 2653012488238213828664713450332819560579647394600558384410338667141034606545782331551451235609804507345742197265625 * 76691610666749329020025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P02LogP5 * (q11EdgeS005G031082P02LogY ^ 2)) = N3.frac (5658676642277741848904333246633718084012249907362458148734751291890861662578043827159034207606418614217603698321) (203463800841988978459137062192367858846038847461691592506555737936093589668568789805913188433470170961977667840273895199689591015869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (203463800841988978459137062192367858846038847461691592506555737936093589668568789805913188433470170961977667840273895199689591015869140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (203463800841988978459137062192367858846038847461691592506555737936093589668568789805913188433470170961977667840273895199689591015869140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5658676642277741848904333246633718084012249907362458148734751291890861662578043827159034207606418614217603698321 : Int) * 203463800841988978459137062192367858846038847461691592506555737936093589668568789805913188433470170961977667840273895199689591015869140625 = (5658676642277741848904333246633718084012249907362458148734751291890861662578043827159034207606418614217603698321 : Int) * 203463800841988978459137062192367858846038847461691592506555737936093589668568789805913188433470170961977667840273895199689591015869140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P02LogP5 * (q11EdgeS005G031082P02LogY ^ 2)) = q11EdgeS005G031082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P02LogY ^ 2) 5 q11EdgeS005G031082P02LogP5 q11EdgeS005G031082P02LogP6 q11EdgeS005G031082P02LogP5_exact hBridge19
def q11EdgeS005G031082P02LogPositive : QI := ⟨((-372904135611 : Rat) / 549755813888), ((-186452067805 : Rat) / 274877906944)⟩
theorem q11EdgeS005G031082P02LogPositive_exact : logPos q11EdgeS005G031082P02LogArgument q11EdgeS005G031082P02LogK = q11EdgeS005G031082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G031082P02LogArgument q11EdgeS005G031082P02LogK q11EdgeS005G031082P02LogDown q11EdgeS005G031082P02LogUp q11EdgeS005G031082P02LogY q11EdgeS005G031082P02LogH0 q11EdgeS005G031082P02LogP6 q11EdgeS005G031082P02LogPositive
    q11EdgeS005G031082P02LogDown_exact q11EdgeS005G031082P02LogUp_exact q11EdgeS005G031082P02LogY_exact q11EdgeS005G031082P02LogH0_exact q11EdgeS005G031082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P02LogDown = N3.frac (139493548533) (137438953472) := by simp only [q11EdgeS005G031082P02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P02LogUp = N3.frac (1115948388265) (1099511627776) := by simp only [q11EdgeS005G031082P02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P02LogY = N3.frac (2054595061) (276932502005) := by simp only [q11EdgeS005G031082P02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G031082P02LogH0 = N3.frac (1838571388535320496694087952183165667988878339629040183238787310027856643178602917230645794266157401933707114668149788) (1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125) := by simp only [q11EdgeS005G031082P02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P02LogP6 = N3.frac (5658676642277741848904333246633718084012249907362458148734751291890861662578043827159034207606418614217603698321) (203463800841988978459137062192367858846038847461691592506555737936093589668568789805913188433470170961977667840273895199689591015869140625) := by simp only [q11EdgeS005G031082P02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (139493548533 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G031082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (276932502005 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 276932502005 ≤ (2054595061 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G031082P02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (509150832649295198686846472451531506468125809799716627548631121860769170499944876398069429937857136490830672272825729975244140625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2054595061 : Int) * (1838571388535320496694087952183165667988878339629040183238787310027856643178602917230645794266157401933707114668149788 : Int) * (509150832649295198686846472451531506468125809799716627548631121860769170499944876398069429937857136490830672272825729975244140625 : Int) = (3777519694180581516559739934455136348794715239531706532652947390812710031490796894622276646739669117461586487217741208432997068 : Int) * 276932502005 * 1838537654349082183264646421080643955481695644458186960396364696328736982336227155765155706277594523590599342705078125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogH0) = N3.frac (3777519694180581516559739934455136348794715239531706532652947390812710031490796894622276646739669117461586487217741208432997068) (509150832649295198686846472451531506468125809799716627548631121860769170499944876398069429937857136490830672272825729975244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (509150832649295198686846472451531506468125809799716627548631121860769170499944876398069429937857136490830672272825729975244140625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (509150832649295198686846472451531506468125809799716627548631121860769170499944876398069429937857136490830672272825729975244140625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (3777519694180581516559739934455136348794715239531706532652947390812710031490796894622276646739669117461586487217741208432997068 : Int) * (509150832649295198686846472451531506468125809799716627548631121860769170499944876398069429937857136490830672272825729975244140625 : Int) = (7555039388361163033119479868910272697589430479063413065305894781625420062981593789244553293479338234923172974435482416865994136 : Int) * 1 * 509150832649295198686846472451531506468125809799716627548631121860769170499944876398069429937857136490830672272825729975244140625 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogH0)) = N3.frac (7555039388361163033119479868910272697589430479063413065305894781625420062981593789244553293479338234923172974435482416865994136) (509150832649295198686846472451531506468125809799716627548631121860769170499944876398069429937857136490830672272825729975244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (203463800841988978459137062192367858846038847461691592506555737936093589668568789805913188433470170961977667840273895199689591015869140625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (56345739434619033465322876286157721765578210110992796102513389871631492582758573668406477616707920929035573277941874502137197539379810772950439453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2054595061 : Int) * (5658676642277741848904333246633718084012249907362458148734751291890861662578043827159034207606418614217603698321 : Int) * (56345739434619033465322876286157721765578210110992796102513389871631492582758573668406477616707920929035573277941874502137197539379810772950439453125 : Int) = (11626289081019912192991851350031732051477951723164614049209623403382333722967097374322489344478196316669952937825660592581 : Int) * 276932502005 * 203463800841988978459137062192367858846038847461691592506555737936093589668568789805913188433470170961977667840273895199689591015869140625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogP6) = N3.frac (11626289081019912192991851350031732051477951723164614049209623403382333722967097374322489344478196316669952937825660592581) (56345739434619033465322876286157721765578210110992796102513389871631492582758573668406477616707920929035573277941874502137197539379810772950439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (276932502005 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (2054595061 : Int) * (2054595061 : Int) * (76691610666749329020025 : Int) = (4221360864685593721 : Int) * 276932502005 * 276932502005 := by decide +kernel
  have hBridge36 : (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) = N3.frac (4221360864685593721) (76691610666749329020025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G031082P02LogY ^ 2) = (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogY) := pow_two q11EdgeS005G031082P02LogY
  have hBridge38 : (q11EdgeS005G031082P02LogY ^ 2) = N3.frac (4221360864685593721) (76691610666749329020025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 76691610666749329020025 - (4221360864685593721 : Int) * 1) * (76691610666749329020025 : Int) = (76687389305884643426304 : Int) * 1 * 76691610666749329020025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G031082P02LogY ^ 2)) = N3.frac (76687389305884643426304) (76691610666749329020025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (56345739434619033465322876286157721765578210110992796102513389871631492582758573668406477616707920929035573277941874502137197539379810772950439453125 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (76691610666749329020025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (56342637978054577738334671327321244855585322263035241918687039825943148999854419065527820664017013140340489665867189841314406507022699724800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (76687389305884643426304 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (11626289081019912192991851350031732051477951723164614049209623403382333722967097374322489344478196316669952937825660592581 : Int) * 76691610666749329020025 * (56342637978054577738334671327321244855585322263035241918687039825943148999854419065527820664017013140340489665867189841314406507022699724800000000000 : Int) = (11626289081019912192991851350031732051477951723164614049209623403382333722967097374322489344478196316669952937825660592581 : Int) * 56345739434619033465322876286157721765578210110992796102513389871631492582758573668406477616707920929035573277941874502137197539379810772950439453125 * (76687389305884643426304 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogP6) / ((1 : Rat) - (q11EdgeS005G031082P02LogY ^ 2))) = N3.frac (11626289081019912192991851350031732051477951723164614049209623403382333722967097374322489344478196316669952937825660592581) (56342637978054577738334671327321244855585322263035241918687039825943148999854419065527820664017013140340489665867189841314406507022699724800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (56342637978054577738334671327321244855585322263035241918687039825943148999854419065527820664017013140340489665867189841314406507022699724800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (28171318989027288869167335663660622427792661131517620959343519912971574499927209532763910332008506570170244832933594920657203253511349862400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (11626289081019912192991851350031732051477951723164614049209623403382333722967097374322489344478196316669952937825660592581 : Int) * (28171318989027288869167335663660622427792661131517620959343519912971574499927209532763910332008506570170244832933594920657203253511349862400000000000 : Int) = (11626289081019912192991851350031732051477951723164614049209623403382333722967097374322489344478196316669952937825660592581 : Int) * 1 * 56342637978054577738334671327321244855585322263035241918687039825943148999854419065527820664017013140340489665867189841314406507022699724800000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogP6) / ((1 : Rat) - (q11EdgeS005G031082P02LogY ^ 2)))) = N3.frac (11626289081019912192991851350031732051477951723164614049209623403382333722967097374322489344478196316669952937825660592581) (28171318989027288869167335663660622427792661131517620959343519912971574499927209532763910332008506570170244832933594920657203253511349862400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G031082P02LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G031082P02LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G031082P02LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G031082P02LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1115948388265 : Int) * 137438953472 - (139493548533 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge70 : (q11EdgeS005G031082P02LogUp - q11EdgeS005G031082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1115948388264 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (139493548533 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 137438953472 * (1115948388264 : Int) = (1 : Int) * 1099511627776 * (139493548533 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G031082P02LogUp - q11EdgeS005G031082P02LogDown) / q11EdgeS005G031082P02LogDown) = N3.frac (1) (1115948388264) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (509150832649295198686846472451531506468125809799716627548631121860769170499944876398069429937857136490830672272825729975244140625 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (28171318989027288869167335663660622427792661131517620959343519912971574499927209532763910332008506570170244832933594920657203253511349862400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6507574686465303728777654538305603780820104721380570441608353099896433709483185402068463286693965017709326556407660426671813951561121818214400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((7555039388361163033119479868910272697589430479063413065305894781625420062981593789244553293479338234923172974435482416865994136 : Int) * 28171318989027288869167335663660622427792661131517620959343519912971574499927209532763910332008506570170244832933594920657203253511349862400000000000 - (11626289081019912192991851350031732051477951723164614049209623403382333722967097374322489344478196316669952937825660592581 : Int) * 509150832649295198686846472451531506468125809799716627548631121860769170499944876398069429937857136490830672272825729975244140625) * (6507574686465303728777654538305603780820104721380570441608353099896433709483185402068463286693965017709326556407660426671813951561121818214400000000000 : Int) = (96562707799424185232298273489536823980132337853400189499601764092069351136222942537908073963959902875373573547165228111869425930695303923954771806013 : Int) * 509150832649295198686846472451531506468125809799716627548631121860769170499944876398069429937857136490830672272825729975244140625 * 28171318989027288869167335663660622427792661131517620959343519912971574499927209532763910332008506570170244832933594920657203253511349862400000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogP6) / ((1 : Rat) - (q11EdgeS005G031082P02LogY ^ 2))))) = N3.frac (96562707799424185232298273489536823980132337853400189499601764092069351136222942537908073963959902875373573547165228111869425930695303923954771806013) (6507574686465303728777654538305603780820104721380570441608353099896433709483185402068463286693965017709326556407660426671813951561121818214400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G031082P02LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6507574686465303728777654538305603780820104721380570441608353099896433709483185402068463286693965017709326556407660426671813951561121818214400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (63550534047512731726344282600640661922071335169732133218831573241176110444171732442074836784120752126067642152418558854216933120714080256000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((96562707799424185232298273489536823980132337853400189499601764092069351136222942537908073963959902875373573547165228111869425930695303923954771806013 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 6507574686465303728777654538305603780820104721380570441608353099896433709483185402068463286693965017709326556407660426671813951561121818214400000000000) * (63550534047512731726344282600640661922071335169732133218831573241176110444171732442074836784120752126067642152418558854216933120714080256000000000000000000000 : Int) = (-43106878304758507652216568846513157580747115034871602645519424293018907663514592905608410068075975434141813211332346047318232892937262158730965275637108947883 : Int) * 6507574686465303728777654538305603780820104721380570441608353099896433709483185402068463286693965017709326556407660426671813951561121818214400000000000 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogP6) / ((1 : Rat) - (q11EdgeS005G031082P02LogY ^ 2))))) + ((q11EdgeS005G031082P02LogK : Rat) * L2.hi)) = N3.frac (-43106878304758507652216568846513157580747115034871602645519424293018907663514592905608410068075975434141813211332346047318232892937262158730965275637108947883) (63550534047512731726344282600640661922071335169732133218831573241176110444171732442074836784120752126067642152418558854216933120714080256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (509150832649295198686846472451531506468125809799716627548631121860769170499944876398069429937857136490830672272825729975244140625 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (28171318989027288869167335663660622427792661131517620959343519912971574499927209532763910332008506570170244832933594920657203253511349862400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1301514937293060745755530907661120756164020944276114088321670619979286741896637080413692657338793003541865311281532085334362790312224363642880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((7555039388361163033119479868910272697589430479063413065305894781625420062981593789244553293479338234923172974435482416865994136 : Int) * 28171318989027288869167335663660622427792661131517620959343519912971574499927209532763910332008506570170244832933594920657203253511349862400000000000 + (11626289081019912192991851350031732051477951723164614049209623403382333722967097374322489344478196316669952937825660592581 : Int) * 509150832649295198686846472451531506468125809799716627548631121860769170499944876398069429937857136490830672272825729975244140625) * (1301514937293060745755530907661120756164020944276114088321670619979286741896637080413692657338793003541865311281532085334362790312224363642880000000000 : Int) = (19312541559884837046459655772176475882266354203127102642852394374976609447654926654550817265319616577234512096831061052159224846442712239881993115687 : Int) * 509150832649295198686846472451531506468125809799716627548631121860769170499944876398069429937857136490830672272825729975244140625 * 28171318989027288869167335663660622427792661131517620959343519912971574499927209532763910332008506570170244832933594920657203253511349862400000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogP6) / ((1 : Rat) - (q11EdgeS005G031082P02LogY ^ 2))))) = N3.frac (19312541559884837046459655772176475882266354203127102642852394374976609447654926654550817265319616577234512096831061052159224846442712239881993115687) (1301514937293060745755530907661120756164020944276114088321670619979286741896637080413692657338793003541865311281532085334362790312224363642880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1301514937293060745755530907661120756164020944276114088321670619979286741896637080413692657338793003541865311281532085334362790312224363642880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1115948388264 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1301514937293060745755530907661120756164020944276114088321670619979286741896637080413692657338793003541865311281532085334362790312224363642880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((19312541559884837046459655772176475882266354203127102642852394374976609447654926654550817265319616577234512096831061052159224846442712239881993115687 : Int) * 1115948388264 + (1 : Int) * 1301514937293060745755530907661120756164020944276114088321670619979286741896637080413692657338793003541865311281532085334362790312224363642880000000000) * (1301514937293060745755530907661120756164020944276114088321670619979286741896637080413692657338793003541865311281532085334362790312224363642880000000000 : Int) = (19312541561051123006438264793941717346027577011337349479920820628517293883900150255992049912750267499432090610723501554178147779643245825801993115687 : Int) * 1301514937293060745755530907661120756164020944276114088321670619979286741896637080413692657338793003541865311281532085334362790312224363642880000000000 * 1115948388264 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogP6) / ((1 : Rat) - (q11EdgeS005G031082P02LogY ^ 2))))) + ((q11EdgeS005G031082P02LogUp - q11EdgeS005G031082P02LogDown) / q11EdgeS005G031082P02LogDown)) = N3.frac (19312541561051123006438264793941717346027577011337349479920820628517293883900150255992049912750267499432090610723501554178147779643245825801993115687) (1301514937293060745755530907661120756164020944276114088321670619979286741896637080413692657338793003541865311281532085334362790312224363642880000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G031082P02LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1301514937293060745755530907661120756164020944276114088321670619979286741896637080413692657338793003541865311281532085334362790312224363642880000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (63550534047512731726344282600640661922071335169732133218831573241176110444171732442074836784120752126067642152418558854216933120714080256000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((19312541561051123006438264793941717346027577011337349479920820628517293883900150255992049912750267499432090610723501554178147779643245825801993115687 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 1301514937293060745755530907661120756164020944276114088321670619979286741896637080413692657338793003541865311281532085334362790312224363642880000000000) * (63550534047512731726344282600640661922071335169732133218831573241176110444171732442074836784120752126067642152418558854216933120714080256000000000000000000000 : Int) = (-43106878304701560095513437741370217478415247830363866691605142615558969297060626481370630680290090472971350879368027251647035241336397064671131215832586273877 : Int) * 1301514937293060745755530907661120756164020944276114088321670619979286741896637080413692657338793003541865311281532085334362790312224363642880000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogP6) / ((1 : Rat) - (q11EdgeS005G031082P02LogY ^ 2))))) + ((q11EdgeS005G031082P02LogUp - q11EdgeS005G031082P02LogDown) / q11EdgeS005G031082P02LogDown)) + ((q11EdgeS005G031082P02LogK : Rat) * L2.lo)) = N3.frac (-43106878304701560095513437741370217478415247830363866691605142615558969297060626481370630680290090472971350879368027251647035241336397064671131215832586273877) (63550534047512731726344282600640661922071335169732133218831573241176110444171732442074836784120752126067642152418558854216933120714080256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (63550534047512731726344282600640661922071335169732133218831573241176110444171732442074836784120752126067642152418558854216933120714080256000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-745808271222 : Int) * 63550534047512731726344282600640661922071335169732133218831573241176110444171732442074836784120752126067642152418558854216933120714080256000000000000000000000 ≤ (-43106878304758507652216568846513157580747115034871602645519424293018907663514592905608410068075975434141813211332346047318232892937262158730965275637108947883 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-43106878304758507652216568846513157580747115034871602645519424293018907663514592905608410068075975434141813211332346047318232892937262158730965275637108947883 : Int) * 1099511627776 < ((-745808271222 : Int)+1) * 63550534047512731726344282600640661922071335169732133218831573241176110444171732442074836784120752126067642152418558854216933120714080256000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogP6) / ((1 : Rat) - (q11EdgeS005G031082P02LogY ^ 2))))) + ((q11EdgeS005G031082P02LogK : Rat) * L2.hi))) = N3.frac (-745808271222) 1099511627776 := root129_rdn_cert (-745808271222 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (63550534047512731726344282600640661922071335169732133218831573241176110444171732442074836784120752126067642152418558854216933120714080256000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-745808271220 : Int)-1) * 63550534047512731726344282600640661922071335169732133218831573241176110444171732442074836784120752126067642152418558854216933120714080256000000000000000000000 < (-43106878304701560095513437741370217478415247830363866691605142615558969297060626481370630680290090472971350879368027251647035241336397064671131215832586273877 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-43106878304701560095513437741370217478415247830363866691605142615558969297060626481370630680290090472971350879368027251647035241336397064671131215832586273877 : Int) * 1099511627776 ≤ (-745808271220 : Int) * 63550534047512731726344282600640661922071335169732133218831573241176110444171732442074836784120752126067642152418558854216933120714080256000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogP6) / ((1 : Rat) - (q11EdgeS005G031082P02LogY ^ 2))))) + ((q11EdgeS005G031082P02LogUp - q11EdgeS005G031082P02LogDown) / q11EdgeS005G031082P02LogDown)) + ((q11EdgeS005G031082P02LogK : Rat) * L2.lo))) = N3.frac (-745808271220) 1099511627776 := root129_rup_cert (-745808271220 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G031082P02LogPositive.lo = N3.frac (-372904135611) (549755813888) := by simp only [q11EdgeS005G031082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G031082P02LogPositive.hi = N3.frac (-186452067805) (274877906944) := by simp only [q11EdgeS005G031082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-745808271222 : Int) * 549755813888 = (-372904135611 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogH0)) - ((2 : Rat) * ((q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogP6) / ((1 : Rat) - (q11EdgeS005G031082P02LogY ^ 2))))) + ((q11EdgeS005G031082P02LogK : Rat) * L2.hi))) = q11EdgeS005G031082P02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-745808271220 : Int) * 274877906944 = (-186452067805 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogH0)) + ((2 : Rat) * ((q11EdgeS005G031082P02LogY * q11EdgeS005G031082P02LogP6) / ((1 : Rat) - (q11EdgeS005G031082P02LogY ^ 2))))) + ((q11EdgeS005G031082P02LogUp - q11EdgeS005G031082P02LogDown) / q11EdgeS005G031082P02LogDown)) + ((q11EdgeS005G031082P02LogK : Rat) * L2.lo))) = q11EdgeS005G031082P02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G031082P02LogValue : QI := ⟨((-372904135611 : Rat) / 549755813888), ((-186452067805 : Rat) / 274877906944)⟩
theorem q11EdgeS005G031082P02LogValue_exact : logI q11EdgeS005G031082P02LogArgument = q11EdgeS005G031082P02LogValue := by
  refine q11LogI082_exact q11EdgeS005G031082P02LogArgument q11EdgeS005G031082P02LogK q11EdgeS005G031082P02LogPositive q11EdgeS005G031082P02LogValue q11EdgeS005G031082P02LogK_exact q11EdgeS005G031082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P02LogArgument = N3.frac (105210369882608833024362882872484588041321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (207321460858047141582429878684808025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 207321460858047141582429878684808025000000 < (105210369882608833024362882872484588041321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G031082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P02LogPositive.lo = N3.frac (-372904135611) (549755813888) := by simp only [q11EdgeS005G031082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G031082P02LogPositive.hi = N3.frac (-186452067805) (274877906944) := by simp only [q11EdgeS005G031082P02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G031082P02LogValue.lo = N3.frac (-372904135611) (549755813888) := by simp only [q11EdgeS005G031082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G031082P02LogValue.hi = N3.frac (-186452067805) (274877906944) := by simp only [q11EdgeS005G031082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-372904135611 : Int) * 549755813888 = (-372904135611 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082P02LogPositive.lo = q11EdgeS005G031082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-186452067805 : Int) * 274877906944 = (-186452067805 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G031082P02LogPositive.hi = q11EdgeS005G031082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G031082P02AtanMagnitude : Rat := ((246119153383355349139 : Rat) / 211271702365625000000)
def q11EdgeS005G031082P02AtanReduced : Rat := ((211271702365625000000 : Rat) / 246119153383355349139)
def q11EdgeS005G031082P02AtanRatio : Rat := ((106729349312433952583 : Rat) / 1618291720630296396556)
def q11EdgeS005G031082P02AtanDown : Rat := ((18128709289 : Rat) / 274877906944)
def q11EdgeS005G031082P02AtanUp : Rat := ((72514837157 : Rat) / 1099511627776)
def q11EdgeS005G031082P02AtanIndex : Nat := 3
theorem q11EdgeS005G031082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G031082P02AtanArgument = q11EdgeS005G031082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G031082P02AtanArgument = N3.frac (-246119153383355349139) (211271702365625000000) := by simp only [q11EdgeS005G031082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-246119153383355349139 : Int) * 1 < (0 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G031082P02AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G031082P02AtanArgument) = N3.frac (246119153383355349139) (211271702365625000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-246119153383355349139) (211271702365625000000))
  have hBridge8 : q11EdgeS005G031082P02AtanMagnitude = N3.frac (246119153383355349139) (211271702365625000000) := by simp only [q11EdgeS005G031082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (246119153383355349139 : Int) * 211271702365625000000 = (246119153383355349139 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G031082P02AtanArgument) = q11EdgeS005G031082P02AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G031082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082P02AtanMagnitude = q11EdgeS005G031082P02AtanReduced := by
  have hBridge1 : q11EdgeS005G031082P02AtanMagnitude = N3.frac (246119153383355349139) (211271702365625000000) := by simp only [q11EdgeS005G031082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 211271702365625000000 < (246119153383355349139 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G031082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (246119153383355349139 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (246119153383355349139 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 211271702365625000000 * (246119153383355349139 : Int) = (211271702365625000000 : Int) * 1 * (246119153383355349139 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G031082P02AtanMagnitude) = N3.frac (211271702365625000000) (246119153383355349139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G031082P02AtanReduced = N3.frac (211271702365625000000) (246119153383355349139) := by simp only [q11EdgeS005G031082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (246119153383355349139 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (246119153383355349139 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (211271702365625000000 : Int) * 246119153383355349139 = (211271702365625000000 : Int) * 246119153383355349139 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G031082P02AtanMagnitude) = q11EdgeS005G031082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G031082P02AtanIndex_exact : atIdx q11EdgeS005G031082P02AtanReduced = q11EdgeS005G031082P02AtanIndex := by
  have hBridge1 : q11EdgeS005G031082P02AtanReduced = N3.frac (211271702365625000000) (246119153383355349139) := by simp only [q11EdgeS005G031082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (246119153383355349139 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 246119153383355349139 ≤ (211271702365625000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (246119153383355349139 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 246119153383355349139 ≤ (211271702365625000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (246119153383355349139 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 246119153383355349139 ≤ (211271702365625000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P02AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G031082P02AtanIndex]
theorem q11EdgeS005G031082P02AtanRatio_exact : (q11EdgeS005G031082P02AtanReduced - (q11EdgeS005G031082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082P02AtanReduced * ((q11EdgeS005G031082P02AtanIndex : Rat) / 4)) = q11EdgeS005G031082P02AtanRatio := by
  have hBridge1 : q11EdgeS005G031082P02AtanReduced = N3.frac (211271702365625000000) (246119153383355349139) := by simp only [q11EdgeS005G031082P02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G031082P02AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G031082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G031082P02AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G031082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (246119153383355349139 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (984476613533421396556 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((211271702365625000000 : Int) * 4 - (3 : Int) * 246119153383355349139) * (984476613533421396556 : Int) = (106729349312433952583 : Int) * 246119153383355349139 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082P02AtanReduced - ((q11EdgeS005G031082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (106729349312433952583) (984476613533421396556) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (246119153383355349139 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (246119153383355349139 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (211271702365625000000 : Int) * (3 : Int) * (246119153383355349139 : Int) = (158453776774218750000 : Int) * 246119153383355349139 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P02AtanReduced * ((q11EdgeS005G031082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (158453776774218750000) (246119153383355349139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (246119153383355349139 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (246119153383355349139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 246119153383355349139 + (158453776774218750000 : Int) * 1) * (246119153383355349139 : Int) = (404572930157574099139 : Int) * 1 * 246119153383355349139 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G031082P02AtanReduced * ((q11EdgeS005G031082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (404572930157574099139) (246119153383355349139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (984476613533421396556 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (246119153383355349139 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1618291720630296396556 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (404572930157574099139 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (106729349312433952583 : Int) * 246119153383355349139 * (1618291720630296396556 : Int) = (106729349312433952583 : Int) * 984476613533421396556 * (404572930157574099139 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G031082P02AtanReduced - ((q11EdgeS005G031082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P02AtanReduced * ((q11EdgeS005G031082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (106729349312433952583) (1618291720630296396556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G031082P02AtanRatio = N3.frac (106729349312433952583) (1618291720630296396556) := by simp only [q11EdgeS005G031082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1618291720630296396556 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1618291720630296396556 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (106729349312433952583 : Int) * 1618291720630296396556 = (106729349312433952583 : Int) * 1618291720630296396556 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082P02AtanReduced - ((q11EdgeS005G031082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P02AtanReduced * ((q11EdgeS005G031082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082P02AtanDown_exact : rdn q11EdgeS005G031082P02AtanRatio = q11EdgeS005G031082P02AtanDown := by
  have hBridge1 : q11EdgeS005G031082P02AtanRatio = N3.frac (106729349312433952583) (1618291720630296396556) := by simp only [q11EdgeS005G031082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1618291720630296396556 : Nat) := by decide +kernel
  have hInt3 : (72514837156 : Int) * 1618291720630296396556 ≤ (106729349312433952583 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (106729349312433952583 : Int) * 1099511627776 < ((72514837156 : Int)+1) * 1618291720630296396556 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G031082P02AtanRatio) = N3.frac (72514837156) 1099511627776 := root129_rdn_cert (72514837156 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P02AtanDown = N3.frac (18128709289) (274877906944) := by simp only [q11EdgeS005G031082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (72514837156 : Int) * 274877906944 = (18128709289 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G031082P02AtanRatio) = q11EdgeS005G031082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G031082P02AtanUp_exact : rup q11EdgeS005G031082P02AtanRatio = q11EdgeS005G031082P02AtanUp := by
  have hBridge1 : q11EdgeS005G031082P02AtanRatio = N3.frac (106729349312433952583) (1618291720630296396556) := by simp only [q11EdgeS005G031082P02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1618291720630296396556 : Nat) := by decide +kernel
  have hInt3 : ((72514837157 : Int)-1) * 1618291720630296396556 < (106729349312433952583 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (106729349312433952583 : Int) * 1099511627776 ≤ (72514837157 : Int) * 1618291720630296396556 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G031082P02AtanRatio) = N3.frac (72514837157) 1099511627776 := root129_rup_cert (72514837157 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P02AtanUp = N3.frac (72514837157) (1099511627776) := by simp only [q11EdgeS005G031082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (72514837157 : Int) * 1099511627776 = (72514837157 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G031082P02AtanRatio) = q11EdgeS005G031082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G031082P02AtanH0 : Rat := ((8520657310821514715005481619949293699317603735716160176111372411927775788984028850585985324075122500022139395340115413 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G031082P02AtanH1 : Rat := ((37546485051889022597093371816944573890362495237772344914927914351828730974538598509307297672187 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G031082P02AtanH2 : Rat := ((298006270582984516237552158713137001448042533740164854793629776292622133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G031082P02AtanH3 : Rat := ((563284819335579821482535271279498405850104274975 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G031082P02AtanH4 : Rat := ((828178650080691883640807 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G031082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P02AtanP1 : Rat := ((328650100485074885521 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G031082P02AtanP2 : Rat := ((108010888548849819503228048763211255441441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G031082P02AtanP3 : Rat := ((35497789375061717462572664560584114265726034163695681394275761 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G031082P02AtanP4 : Rat := ((11666352045112057067602885195569507075711560696840241055700885906836504431780156481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G031082P02AtanP5 : Rat := ((3834147771920336449203810289496726551513496335321799691616224639890559280831991264005866659260541211601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G031082P02AtanP6 : Rat := ((1260093050516244557599331593453470038602192222632793344972316403628929567362494505232896730174760652859987552829857712129121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G031082P02AtanH6_exact : hsum (-q11EdgeS005G031082P02AtanDown ^ 2) 6 0 = q11EdgeS005G031082P02AtanH6 := by
  have hBridge1 : q11EdgeS005G031082P02AtanDown = N3.frac (18128709289) (274877906944) := by simp only [q11EdgeS005G031082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18128709289 : Int) * (18128709289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (328650100485074885521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P02AtanDown ^ 2) = (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) := pow_two q11EdgeS005G031082P02AtanDown
  have hBridge8 : (q11EdgeS005G031082P02AtanDown ^ 2) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P02AtanDown ^ 2)) = N3.frac (-328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G031082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G031082P02AtanH5_exact : hsum (-q11EdgeS005G031082P02AtanDown ^ 2) 5 1 = q11EdgeS005G031082P02AtanH5 := by
  have hBridge1 : q11EdgeS005G031082P02AtanDown = N3.frac (18128709289) (274877906944) := by simp only [q11EdgeS005G031082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18128709289 : Int) * (18128709289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (328650100485074885521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P02AtanDown ^ 2) = (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) := pow_two q11EdgeS005G031082P02AtanDown
  have hBridge8 : (q11EdgeS005G031082P02AtanDown ^ 2) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P02AtanDown ^ 2)) = N3.frac (-328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-328650100485074885521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH6)) = q11EdgeS005G031082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P02AtanDown ^ 2) 5 0 q11EdgeS005G031082P02AtanH6 q11EdgeS005G031082P02AtanH5 q11EdgeS005G031082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ff05f3f0edab405e : q11EdgeS005G031082P02AtanH4 = N3.frac (828178650080691883640807) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P02AtanH4_exact : hsum (-q11EdgeS005G031082P02AtanDown ^ 2) 4 2 = q11EdgeS005G031082P02AtanH4 := by
  have hBridge1 : q11EdgeS005G031082P02AtanDown = N3.frac (18128709289) (274877906944) := by simp only [q11EdgeS005G031082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18128709289 : Int) * (18128709289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (328650100485074885521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P02AtanDown ^ 2) = (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) := pow_two q11EdgeS005G031082P02AtanDown
  have hBridge8 : (q11EdgeS005G031082P02AtanDown ^ 2) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P02AtanDown ^ 2)) = N3.frac (-328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P02AtanH4 = N3.frac (828178650080691883640807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ff05f3f0edab405e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-328650100485074885521 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-328650100485074885521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH5) = N3.frac (-328650100485074885521) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-328650100485074885521 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828178650080691883640807 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH5)) = N3.frac (828178650080691883640807) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828178650080691883640807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828178650080691883640807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH5)) = q11EdgeS005G031082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P02AtanDown ^ 2) 4 1 q11EdgeS005G031082P02AtanH5 q11EdgeS005G031082P02AtanH4 q11EdgeS005G031082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f3d91217457d1776 : q11EdgeS005G031082P02AtanH3 = N3.frac (563284819335579821482535271279498405850104274975) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P02AtanH3_exact : hsum (-q11EdgeS005G031082P02AtanDown ^ 2) 3 3 = q11EdgeS005G031082P02AtanH3 := by
  have hBridge1 : q11EdgeS005G031082P02AtanDown = N3.frac (18128709289) (274877906944) := by simp only [q11EdgeS005G031082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18128709289 : Int) * (18128709289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (328650100485074885521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P02AtanDown ^ 2) = (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) := pow_two q11EdgeS005G031082P02AtanDown
  have hBridge8 : (q11EdgeS005G031082P02AtanDown ^ 2) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P02AtanDown ^ 2)) = N3.frac (-328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P02AtanH3 = N3.frac (563284819335579821482535271279498405850104274975) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f3d91217457d1776
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P02AtanH4 = N3.frac (828178650080691883640807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ff05f3f0edab405e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-328650100485074885521 : Int) * (828178650080691883640807 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-272180996568613059506567517500238308209055447 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH4) = N3.frac (-272180996568613059506567517500238308209055447) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-272180996568613059506567517500238308209055447 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563284819335579821482535271279498405850104274975 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH4)) = N3.frac (563284819335579821482535271279498405850104274975) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563284819335579821482535271279498405850104274975 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563284819335579821482535271279498405850104274975 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH4)) = q11EdgeS005G031082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P02AtanDown ^ 2) 3 2 q11EdgeS005G031082P02AtanH4 q11EdgeS005G031082P02AtanH3 q11EdgeS005G031082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d080dd596659be9f : q11EdgeS005G031082P02AtanH2 = N3.frac (298006270582984516237552158713137001448042533740164854793629776292622133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P02AtanH2_exact : hsum (-q11EdgeS005G031082P02AtanDown ^ 2) 2 4 = q11EdgeS005G031082P02AtanH2 := by
  have hBridge1 : q11EdgeS005G031082P02AtanDown = N3.frac (18128709289) (274877906944) := by simp only [q11EdgeS005G031082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18128709289 : Int) * (18128709289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (328650100485074885521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P02AtanDown ^ 2) = (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) := pow_two q11EdgeS005G031082P02AtanDown
  have hBridge8 : (q11EdgeS005G031082P02AtanDown ^ 2) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P02AtanDown ^ 2)) = N3.frac (-328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P02AtanH2 = N3.frac (298006270582984516237552158713137001448042533740164854793629776292622133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d080dd596659be9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P02AtanH3 = N3.frac (563284819335579821482535271279498405850104274975) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f3d91217457d1776
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-328650100485074885521 : Int) * (563284819335579821482535271279498405850104274975 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-185123612476355561143140914347332692249224723393002575369410830136975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH3) = N3.frac (-185123612476355561143140914347332692249224723393002575369410830136975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-185123612476355561143140914347332692249224723393002575369410830136975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298006270582984516237552158713137001448042533740164854793629776292622133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH3)) = N3.frac (298006270582984516237552158713137001448042533740164854793629776292622133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298006270582984516237552158713137001448042533740164854793629776292622133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298006270582984516237552158713137001448042533740164854793629776292622133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH3)) = q11EdgeS005G031082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P02AtanDown ^ 2) 2 3 q11EdgeS005G031082P02AtanH3 q11EdgeS005G031082P02AtanH2 q11EdgeS005G031082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e8a5ba5a1d85e810 : q11EdgeS005G031082P02AtanH1 = N3.frac (37546485051889022597093371816944573890362495237772344914927914351828730974538598509307297672187) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P02AtanH1_exact : hsum (-q11EdgeS005G031082P02AtanDown ^ 2) 1 5 = q11EdgeS005G031082P02AtanH1 := by
  have hBridge1 : q11EdgeS005G031082P02AtanDown = N3.frac (18128709289) (274877906944) := by simp only [q11EdgeS005G031082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18128709289 : Int) * (18128709289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (328650100485074885521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P02AtanDown ^ 2) = (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) := pow_two q11EdgeS005G031082P02AtanDown
  have hBridge8 : (q11EdgeS005G031082P02AtanDown ^ 2) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P02AtanDown ^ 2)) = N3.frac (-328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P02AtanH1 = N3.frac (37546485051889022597093371816944573890362495237772344914927914351828730974538598509307297672187) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e8a5ba5a1d85e810
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P02AtanH2 = N3.frac (298006270582984516237552158713137001448042533740164854793629776292622133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d080dd596659be9f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-328650100485074885521 : Int) * (298006270582984516237552158713137001448042533740164854793629776292622133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-97939790772280277147504504860734525868640677174156996827961152240235445087863820961885836293 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH2) = N3.frac (-97939790772280277147504504860734525868640677174156996827961152240235445087863820961885836293) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-97939790772280277147504504860734525868640677174156996827961152240235445087863820961885836293 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37546485051889022597093371816944573890362495237772344914927914351828730974538598509307297672187 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH2)) = N3.frac (37546485051889022597093371816944573890362495237772344914927914351828730974538598509307297672187) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37546485051889022597093371816944573890362495237772344914927914351828730974538598509307297672187 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37546485051889022597093371816944573890362495237772344914927914351828730974538598509307297672187 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH2)) = q11EdgeS005G031082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P02AtanDown ^ 2) 1 4 q11EdgeS005G031082P02AtanH2 q11EdgeS005G031082P02AtanH1 q11EdgeS005G031082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_18cc5b5f6730e718 : q11EdgeS005G031082P02AtanH0 = N3.frac (8520657310821514715005481619949293699317603735716160176111372411927775788984028850585985324075122500022139395340115413) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P02AtanH0_exact : hsum (-q11EdgeS005G031082P02AtanDown ^ 2) 0 6 = q11EdgeS005G031082P02AtanH0 := by
  have hBridge1 : q11EdgeS005G031082P02AtanDown = N3.frac (18128709289) (274877906944) := by simp only [q11EdgeS005G031082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18128709289 : Int) * (18128709289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (328650100485074885521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P02AtanDown ^ 2) = (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) := pow_two q11EdgeS005G031082P02AtanDown
  have hBridge8 : (q11EdgeS005G031082P02AtanDown ^ 2) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P02AtanDown ^ 2)) = N3.frac (-328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P02AtanH0 = N3.frac (8520657310821514715005481619949293699317603735716160176111372411927775788984028850585985324075122500022139395340115413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_18cc5b5f6730e718
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P02AtanH1 = N3.frac (37546485051889022597093371816944573890362495237772344914927914351828730974538598509307297672187) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e8a5ba5a1d85e810
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-328650100485074885521 : Int) * (37546485051889022597093371816944573890362495237772344914927914351828730974538598509307297672187 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-12339656085164689403698001738057665344977300044013117916179878429188332155835822448416711748392043440045978810704427 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH1) = N3.frac (-12339656085164689403698001738057665344977300044013117916179878429188332155835822448416711748392043440045978810704427) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-12339656085164689403698001738057665344977300044013117916179878429188332155835822448416711748392043440045978810704427 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8520657310821514715005481619949293699317603735716160176111372411927775788984028850585985324075122500022139395340115413 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH1)) = N3.frac (8520657310821514715005481619949293699317603735716160176111372411927775788984028850585985324075122500022139395340115413) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8520657310821514715005481619949293699317603735716160176111372411927775788984028850585985324075122500022139395340115413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8520657310821514715005481619949293699317603735716160176111372411927775788984028850585985324075122500022139395340115413 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P02AtanDown ^ 2)) * q11EdgeS005G031082P02AtanH1)) = q11EdgeS005G031082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P02AtanDown ^ 2) 0 5 q11EdgeS005G031082P02AtanH1 q11EdgeS005G031082P02AtanH0 q11EdgeS005G031082P02AtanH1_exact hBridge33
theorem q11EdgeS005G031082P02AtanP0_exact : (q11EdgeS005G031082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P02AtanP0 := by
  have hBridge1 : q11EdgeS005G031082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7912c283031bb7eb : q11EdgeS005G031082P02AtanP1 = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P02AtanP1_exact : (q11EdgeS005G031082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P02AtanP1 := by
  have hBridge1 : q11EdgeS005G031082P02AtanP1 = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7912c283031bb7eb
  have hBridge2 : q11EdgeS005G031082P02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P02AtanDown = N3.frac (18128709289) (274877906944) := by simp only [q11EdgeS005G031082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18128709289 : Int) * (18128709289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (328650100485074885521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P02AtanDown ^ 2) = (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) := pow_two q11EdgeS005G031082P02AtanDown
  have hBridge10 : (q11EdgeS005G031082P02AtanDown ^ 2) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (328650100485074885521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (328650100485074885521 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P02AtanP0 * (q11EdgeS005G031082P02AtanDown ^ 2)) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (328650100485074885521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (328650100485074885521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P02AtanP0 * (q11EdgeS005G031082P02AtanDown ^ 2)) = q11EdgeS005G031082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P02AtanDown ^ 2) 0 q11EdgeS005G031082P02AtanP0 q11EdgeS005G031082P02AtanP1 q11EdgeS005G031082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c43d298f97b8cd53 : q11EdgeS005G031082P02AtanP2 = N3.frac (108010888548849819503228048763211255441441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P02AtanP2_exact : (q11EdgeS005G031082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P02AtanP2 := by
  have hBridge1 : q11EdgeS005G031082P02AtanP2 = N3.frac (108010888548849819503228048763211255441441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c43d298f97b8cd53
  have hBridge2 : q11EdgeS005G031082P02AtanP1 = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_7912c283031bb7eb
  have hBridge3 : q11EdgeS005G031082P02AtanDown = N3.frac (18128709289) (274877906944) := by simp only [q11EdgeS005G031082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18128709289 : Int) * (18128709289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (328650100485074885521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P02AtanDown ^ 2) = (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) := pow_two q11EdgeS005G031082P02AtanDown
  have hBridge10 : (q11EdgeS005G031082P02AtanDown ^ 2) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (328650100485074885521 : Int) * (328650100485074885521 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (108010888548849819503228048763211255441441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P02AtanP1 * (q11EdgeS005G031082P02AtanDown ^ 2)) = N3.frac (108010888548849819503228048763211255441441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108010888548849819503228048763211255441441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (108010888548849819503228048763211255441441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P02AtanP1 * (q11EdgeS005G031082P02AtanDown ^ 2)) = q11EdgeS005G031082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P02AtanDown ^ 2) 1 q11EdgeS005G031082P02AtanP1 q11EdgeS005G031082P02AtanP2 q11EdgeS005G031082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_748031e0eaafc6ea : q11EdgeS005G031082P02AtanP3 = N3.frac (35497789375061717462572664560584114265726034163695681394275761) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P02AtanP3_exact : (q11EdgeS005G031082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P02AtanP3 := by
  have hBridge1 : q11EdgeS005G031082P02AtanP3 = N3.frac (35497789375061717462572664560584114265726034163695681394275761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_748031e0eaafc6ea
  have hBridge2 : q11EdgeS005G031082P02AtanP2 = N3.frac (108010888548849819503228048763211255441441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c43d298f97b8cd53
  have hBridge3 : q11EdgeS005G031082P02AtanDown = N3.frac (18128709289) (274877906944) := by simp only [q11EdgeS005G031082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18128709289 : Int) * (18128709289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (328650100485074885521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P02AtanDown ^ 2) = (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) := pow_two q11EdgeS005G031082P02AtanDown
  have hBridge10 : (q11EdgeS005G031082P02AtanDown ^ 2) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108010888548849819503228048763211255441441 : Int) * (328650100485074885521 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (35497789375061717462572664560584114265726034163695681394275761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P02AtanP2 * (q11EdgeS005G031082P02AtanDown ^ 2)) = N3.frac (35497789375061717462572664560584114265726034163695681394275761) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35497789375061717462572664560584114265726034163695681394275761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (35497789375061717462572664560584114265726034163695681394275761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P02AtanP2 * (q11EdgeS005G031082P02AtanDown ^ 2)) = q11EdgeS005G031082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P02AtanDown ^ 2) 2 q11EdgeS005G031082P02AtanP2 q11EdgeS005G031082P02AtanP3 q11EdgeS005G031082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0a73f295bff1dab1 : q11EdgeS005G031082P02AtanP4 = N3.frac (11666352045112057067602885195569507075711560696840241055700885906836504431780156481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P02AtanP4_exact : (q11EdgeS005G031082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P02AtanP4 := by
  have hBridge1 : q11EdgeS005G031082P02AtanP4 = N3.frac (11666352045112057067602885195569507075711560696840241055700885906836504431780156481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0a73f295bff1dab1
  have hBridge2 : q11EdgeS005G031082P02AtanP3 = N3.frac (35497789375061717462572664560584114265726034163695681394275761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_748031e0eaafc6ea
  have hBridge3 : q11EdgeS005G031082P02AtanDown = N3.frac (18128709289) (274877906944) := by simp only [q11EdgeS005G031082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18128709289 : Int) * (18128709289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (328650100485074885521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P02AtanDown ^ 2) = (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) := pow_two q11EdgeS005G031082P02AtanDown
  have hBridge10 : (q11EdgeS005G031082P02AtanDown ^ 2) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35497789375061717462572664560584114265726034163695681394275761 : Int) * (328650100485074885521 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (11666352045112057067602885195569507075711560696840241055700885906836504431780156481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P02AtanP3 * (q11EdgeS005G031082P02AtanDown ^ 2)) = N3.frac (11666352045112057067602885195569507075711560696840241055700885906836504431780156481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11666352045112057067602885195569507075711560696840241055700885906836504431780156481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (11666352045112057067602885195569507075711560696840241055700885906836504431780156481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P02AtanP3 * (q11EdgeS005G031082P02AtanDown ^ 2)) = q11EdgeS005G031082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P02AtanDown ^ 2) 3 q11EdgeS005G031082P02AtanP3 q11EdgeS005G031082P02AtanP4 q11EdgeS005G031082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dc5d83cb3b5c1df2 : q11EdgeS005G031082P02AtanP5 = N3.frac (3834147771920336449203810289496726551513496335321799691616224639890559280831991264005866659260541211601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P02AtanP5_exact : (q11EdgeS005G031082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P02AtanP5 := by
  have hBridge1 : q11EdgeS005G031082P02AtanP5 = N3.frac (3834147771920336449203810289496726551513496335321799691616224639890559280831991264005866659260541211601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dc5d83cb3b5c1df2
  have hBridge2 : q11EdgeS005G031082P02AtanP4 = N3.frac (11666352045112057067602885195569507075711560696840241055700885906836504431780156481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0a73f295bff1dab1
  have hBridge3 : q11EdgeS005G031082P02AtanDown = N3.frac (18128709289) (274877906944) := by simp only [q11EdgeS005G031082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18128709289 : Int) * (18128709289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (328650100485074885521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P02AtanDown ^ 2) = (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) := pow_two q11EdgeS005G031082P02AtanDown
  have hBridge10 : (q11EdgeS005G031082P02AtanDown ^ 2) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11666352045112057067602885195569507075711560696840241055700885906836504431780156481 : Int) * (328650100485074885521 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3834147771920336449203810289496726551513496335321799691616224639890559280831991264005866659260541211601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P02AtanP4 * (q11EdgeS005G031082P02AtanDown ^ 2)) = N3.frac (3834147771920336449203810289496726551513496335321799691616224639890559280831991264005866659260541211601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3834147771920336449203810289496726551513496335321799691616224639890559280831991264005866659260541211601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3834147771920336449203810289496726551513496335321799691616224639890559280831991264005866659260541211601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P02AtanP4 * (q11EdgeS005G031082P02AtanDown ^ 2)) = q11EdgeS005G031082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P02AtanDown ^ 2) 4 q11EdgeS005G031082P02AtanP4 q11EdgeS005G031082P02AtanP5 q11EdgeS005G031082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7da439b440c02e65 : q11EdgeS005G031082P02AtanP6 = N3.frac (1260093050516244557599331593453470038602192222632793344972316403628929567362494505232896730174760652859987552829857712129121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P02AtanP6_exact : (q11EdgeS005G031082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P02AtanP6 := by
  have hBridge1 : q11EdgeS005G031082P02AtanP6 = N3.frac (1260093050516244557599331593453470038602192222632793344972316403628929567362494505232896730174760652859987552829857712129121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7da439b440c02e65
  have hBridge2 : q11EdgeS005G031082P02AtanP5 = N3.frac (3834147771920336449203810289496726551513496335321799691616224639890559280831991264005866659260541211601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dc5d83cb3b5c1df2
  have hBridge3 : q11EdgeS005G031082P02AtanDown = N3.frac (18128709289) (274877906944) := by simp only [q11EdgeS005G031082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18128709289 : Int) * (18128709289 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (328650100485074885521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P02AtanDown ^ 2) = (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanDown) := pow_two q11EdgeS005G031082P02AtanDown
  have hBridge10 : (q11EdgeS005G031082P02AtanDown ^ 2) = N3.frac (328650100485074885521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3834147771920336449203810289496726551513496335321799691616224639890559280831991264005866659260541211601 : Int) * (328650100485074885521 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1260093050516244557599331593453470038602192222632793344972316403628929567362494505232896730174760652859987552829857712129121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P02AtanP5 * (q11EdgeS005G031082P02AtanDown ^ 2)) = N3.frac (1260093050516244557599331593453470038602192222632793344972316403628929567362494505232896730174760652859987552829857712129121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1260093050516244557599331593453470038602192222632793344972316403628929567362494505232896730174760652859987552829857712129121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1260093050516244557599331593453470038602192222632793344972316403628929567362494505232896730174760652859987552829857712129121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P02AtanP5 * (q11EdgeS005G031082P02AtanDown ^ 2)) = q11EdgeS005G031082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P02AtanDown ^ 2) 5 q11EdgeS005G031082P02AtanP5 q11EdgeS005G031082P02AtanP6 q11EdgeS005G031082P02AtanP5_exact hBridge19
def q11EdgeS005G031082P02AtanSeries : QI := ⟨((151727047344153332828522313174753255022595898066219241338552669994590138122817843230038852061830190794409786439205480729888222943176322599453434243820591 : Rat) / (45045 * 2 ^ 494)), ((151727047346248879957973520361829559896498583705697242113353430376484311276137596422857090477481995334314721776675874910282599880584165826539546790745041 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G031082P02AtanShifted : QI := ⟨((155858236935948054534039622406968740643174302709567560689389663727096660274403816238730579881765792449017891108889581683655854249328699204912549790098699092643698392831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((155858236936147901481876985798942661141164726166624129629967837283134260516384874156826552427897349758464572791516373846765785322935649115332910048803531598123283300609 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G031082P02AtanPositive : QI := ⟨((189273115286719362818305008458409071961178249180595673671840137393245556525141885297909649748016212889335229422358876588262130146766417297341036748725554040153724632831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((189273115286919209767240959064828178944032610506527501801812417225348341341267089506992535340828522873456279764458285906379048752501209093138939617309086083224105173249 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G031082P02AtanValue : QI := ⟨((-473580950941 : Rat) / 549755813888), ((-118395237735 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_8473d528826ea48f : q11EdgeS005G031082P02AtanSeries.lo = N3.frac (151727047344153332828522313174753255022595898066219241338552669994590138122817843230038852061830190794409786439205480729888222943176322599453434243820591) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_033293761aad3cac : q11EdgeS005G031082P02AtanSeries.hi = N3.frac (151727047346248879957973520361829559896498583705697242113353430376484311276137596422857090477481995334314721776675874910282599880584165826539546790745041) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P02AtanSeries_exact : atser q11EdgeS005G031082P02AtanRatio = q11EdgeS005G031082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G031082P02AtanRatio q11EdgeS005G031082P02AtanDown q11EdgeS005G031082P02AtanUp q11EdgeS005G031082P02AtanH0 q11EdgeS005G031082P02AtanP6 q11EdgeS005G031082P02AtanSeries
    q11EdgeS005G031082P02AtanDown_exact q11EdgeS005G031082P02AtanUp_exact q11EdgeS005G031082P02AtanH0_exact q11EdgeS005G031082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P02AtanDown = N3.frac (18128709289) (274877906944) := by simp only [q11EdgeS005G031082P02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P02AtanUp = N3.frac (72514837157) (1099511627776) := by simp only [q11EdgeS005G031082P02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P02AtanH0 = N3.frac (8520657310821514715005481619949293699317603735716160176111372411927775788984028850585985324075122500022139395340115413) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_18cc5b5f6730e718
  have hBridge7 : q11EdgeS005G031082P02AtanP6 = N3.frac (1260093050516244557599331593453470038602192222632793344972316403628929567362494505232896730174760652859987552829857712129121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7da439b440c02e65
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (18128709289 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G031082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (18128709289 : Int) * (8520657310821514715005481619949293699317603735716160176111372411927775788984028850585985324075122500022139395340115413 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (154468519339075754034970062329493528395808215804898654052082112942653403342864067696262145237778348599964261161955193601985171357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanH0) = N3.frac (154468519339075754034970062329493528395808215804898654052082112942653403342864067696262145237778348599964261161955193601985171357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18128709289 : Int) * (1260093050516244557599331593453470038602192222632793344972316403628929567362494505232896730174760652859987552829857712129121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (22843860589898188956746698198431093878090750722206676749017013834314848756971205367227074060696910040854560765411019742423483840104969 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanP6) = N3.frac (22843860589898188956746698198431093878090750722206676749017013834314848756971205367227074060696910040854560765411019742423483840104969) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (22843860589898188956746698198431093878090750722206676749017013834314848756971205367227074060696910040854560765411019742423483840104969 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (22843860589898188956746698198431093878090750722206676749017013834314848756971205367227074060696910040854560765411019742423483840104969 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanP6) / (13 : Rat)) = N3.frac (22843860589898188956746698198431093878090750722206676749017013834314848756971205367227074060696910040854560765411019742423483840104969) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((154468519339075754034970062329493528395808215804898654052082112942653403342864067696262145237778348599964261161955193601985171357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (22843860589898188956746698198431093878090750722206676749017013834314848756971205367227074060696910040854560765411019742423483840104969 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (151727047344153332828522313174753255022595898066219241338552669994590138122817843230038852061830190794409786439205480729888222943176322599453434243820591 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanH0) - ((q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanP6) / (13 : Rat))) = N3.frac (151727047344153332828522313174753255022595898066219241338552669994590138122817843230038852061830190794409786439205480729888222943176322599453434243820591) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((154468519339075754034970062329493528395808215804898654052082112942653403342864067696262145237778348599964261161955193601985171357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (22843860589898188956746698198431093878090750722206676749017013834314848756971205367227074060696910040854560765411019742423483840104969 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (151727047344153491136476201169202725277214413193699816507455174886860008810723715031940737872283385678033027068792063851994327241543137594196446171255761 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanH0) + ((q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanP6) / (13 : Rat))) = N3.frac (151727047344153491136476201169202725277214413193699816507455174886860008810723715031940737872283385678033027068792063851994327241543137594196446171255761) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((72514837157 : Int) * 274877906944 - (18128709289 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G031082P02AtanUp - q11EdgeS005G031082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((151727047344153491136476201169202725277214413193699816507455174886860008810723715031940737872283385678033027068792063851994327241543137594196446171255761 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (151727047346248879957973520361829559896498583705697242113353430376484311276137596422857090477481995334314721776675874910282599880584165826539546790745041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanH0) + ((q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P02AtanUp - q11EdgeS005G031082P02AtanDown)) = N3.frac (151727047346248879957973520361829559896498583705697242113353430376484311276137596422857090477481995334314721776675874910282599880584165826539546790745041) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G031082P02AtanSeries.lo = N3.frac (151727047344153332828522313174753255022595898066219241338552669994590138122817843230038852061830190794409786439205480729888222943176322599453434243820591) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8473d528826ea48f
  have hBridge52 : q11EdgeS005G031082P02AtanSeries.hi = N3.frac (151727047346248879957973520361829559896498583705697242113353430376484311276137596422857090477481995334314721776675874910282599880584165826539546790745041) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_033293761aad3cac
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (151727047344153332828522313174753255022595898066219241338552669994590138122817843230038852061830190794409786439205480729888222943176322599453434243820591 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (151727047344153332828522313174753255022595898066219241338552669994590138122817843230038852061830190794409786439205480729888222943176322599453434243820591 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanH0) - ((q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanP6) / (13 : Rat))) = q11EdgeS005G031082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (151727047346248879957973520361829559896498583705697242113353430376484311276137596422857090477481995334314721776675874910282599880584165826539546790745041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (151727047346248879957973520361829559896498583705697242113353430376484311276137596422857090477481995334314721776675874910282599880584165826539546790745041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanH0) + ((q11EdgeS005G031082P02AtanDown * q11EdgeS005G031082P02AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P02AtanUp - q11EdgeS005G031082P02AtanDown)) = q11EdgeS005G031082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d18d72804b1c481c : q11EdgeS005G031082P02AtanShifted.lo = N3.frac (155858236935948054534039622406968740643174302709567560689389663727096660274403816238730579881765792449017891108889581683655854249328699204912549790098699092643698392831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ab08fe37efbdacb : q11EdgeS005G031082P02AtanShifted.hi = N3.frac (155858236936147901481876985798942661141164726166624129629967837283134260516384874156826552427897349758464572791516373846765785322935649115332910048803531598123283300609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P02AtanShifted_exact : atanS q11EdgeS005G031082P02AtanReduced = q11EdgeS005G031082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G031082P02AtanReduced q11EdgeS005G031082P02AtanRatio q11EdgeS005G031082P02AtanIndex q11EdgeS005G031082P02AtanSeries q11EdgeS005G031082P02AtanShifted
    q11EdgeS005G031082P02AtanIndex_exact q11EdgeS005G031082P02AtanRatio_exact q11EdgeS005G031082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P02AtanSeries.lo = N3.frac (151727047344153332828522313174753255022595898066219241338552669994590138122817843230038852061830190794409786439205480729888222943176322599453434243820591) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8473d528826ea48f
  have hBridge9 : q11EdgeS005G031082P02AtanSeries.hi = N3.frac (151727047346248879957973520361829559896498583705697242113353430376484311276137596422857090477481995334314721776675874910282599880584165826539546790745041) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_033293761aad3cac
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (151727047344153332828522313174753255022595898066219241338552669994590138122817843230038852061830190794409786439205480729888222943176322599453434243820591 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (155858236935948054534039622406968740643174302709567560689389663727096660274403816238730579881765792449017891108889581683655854249328699204912549790098699092643698392831 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G031082P02AtanSeries.lo) = N3.frac (155858236935948054534039622406968740643174302709567560689389663727096660274403816238730579881765792449017891108889581683655854249328699204912549790098699092643698392831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (151727047346248879957973520361829559896498583705697242113353430376484311276137596422857090477481995334314721776675874910282599880584165826539546790745041 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (155858236936147901481876985798942661141164726166624129629967837283134260516384874156826552427897349758464572791516373846765785322935649115332910048803531598123283300609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G031082P02AtanSeries.hi) = N3.frac (155858236936147901481876985798942661141164726166624129629967837283134260516384874156826552427897349758464572791516373846765785322935649115332910048803531598123283300609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G031082P02AtanShifted.lo = N3.frac (155858236935948054534039622406968740643174302709567560689389663727096660274403816238730579881765792449017891108889581683655854249328699204912549790098699092643698392831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d18d72804b1c481c
  have hBridge21 : q11EdgeS005G031082P02AtanShifted.hi = N3.frac (155858236936147901481876985798942661141164726166624129629967837283134260516384874156826552427897349758464572791516373846765785322935649115332910048803531598123283300609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0ab08fe37efbdacb
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (155858236935948054534039622406968740643174302709567560689389663727096660274403816238730579881765792449017891108889581683655854249328699204912549790098699092643698392831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (155858236935948054534039622406968740643174302709567560689389663727096660274403816238730579881765792449017891108889581683655854249328699204912549790098699092643698392831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G031082P02AtanSeries.lo) = q11EdgeS005G031082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (155858236936147901481876985798942661141164726166624129629967837283134260516384874156826552427897349758464572791516373846765785322935649115332910048803531598123283300609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (155858236936147901481876985798942661141164726166624129629967837283134260516384874156826552427897349758464572791516373846765785322935649115332910048803531598123283300609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G031082P02AtanSeries.hi) = q11EdgeS005G031082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G031082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7938072c180352ee : q11EdgeS005G031082P02AtanPositive.lo = N3.frac (189273115286719362818305008458409071961178249180595673671840137393245556525141885297909649748016212889335229422358876588262130146766417297341036748725554040153724632831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ebbcfc9634eceed : q11EdgeS005G031082P02AtanPositive.hi = N3.frac (189273115286919209767240959064828178944032610506527501801812417225348341341267089506992535340828522873456279764458285906379048752501209093138939617309086083224105173249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G031082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P02AtanPositive_exact : atanP q11EdgeS005G031082P02AtanMagnitude = q11EdgeS005G031082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082P02AtanMagnitude q11EdgeS005G031082P02AtanReduced q11EdgeS005G031082P02AtanShifted q11EdgeS005G031082P02AtanPositive
    q11EdgeS005G031082P02AtanReduced_exact q11EdgeS005G031082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P02AtanMagnitude = N3.frac (246119153383355349139) (211271702365625000000) := by simp only [q11EdgeS005G031082P02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 211271702365625000000 < (246119153383355349139 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G031082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G031082P02AtanShifted.lo = N3.frac (155858236935948054534039622406968740643174302709567560689389663727096660274403816238730579881765792449017891108889581683655854249328699204912549790098699092643698392831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d18d72804b1c481c
  have hBridge24 : q11EdgeS005G031082P02AtanShifted.hi = N3.frac (155858236936147901481876985798942661141164726166624129629967837283134260516384874156826552427897349758464572791516373846765785322935649115332910048803531598123283300609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0ab08fe37efbdacb
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (155858236936147901481876985798942661141164726166624129629967837283134260516384874156826552427897349758464572791516373846765785322935649115332910048803531598123283300609 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (189273115286719362818305008458409071961178249180595673671840137393245556525141885297909649748016212889335229422358876588262130146766417297341036748725554040153724632831 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082P02AtanShifted.hi) = N3.frac (189273115286719362818305008458409071961178249180595673671840137393245556525141885297909649748016212889335229422358876588262130146766417297341036748725554040153724632831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (155858236935948054534039622406968740643174302709567560689389663727096660274403816238730579881765792449017891108889581683655854249328699204912549790098699092643698392831 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (189273115286919209767240959064828178944032610506527501801812417225348341341267089506992535340828522873456279764458285906379048752501209093138939617309086083224105173249 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082P02AtanShifted.lo) = N3.frac (189273115286919209767240959064828178944032610506527501801812417225348341341267089506992535340828522873456279764458285906379048752501209093138939617309086083224105173249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G031082P02AtanPositive.lo = N3.frac (189273115286719362818305008458409071961178249180595673671840137393245556525141885297909649748016212889335229422358876588262130146766417297341036748725554040153724632831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7938072c180352ee
  have hBridge46 : q11EdgeS005G031082P02AtanPositive.hi = N3.frac (189273115286919209767240959064828178944032610506527501801812417225348341341267089506992535340828522873456279764458285906379048752501209093138939617309086083224105173249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0ebbcfc9634eceed
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (189273115286719362818305008458409071961178249180595673671840137393245556525141885297909649748016212889335229422358876588262130146766417297341036748725554040153724632831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (189273115286719362818305008458409071961178249180595673671840137393245556525141885297909649748016212889335229422358876588262130146766417297341036748725554040153724632831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082P02AtanShifted.hi) = q11EdgeS005G031082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (189273115286919209767240959064828178944032610506527501801812417225348341341267089506992535340828522873456279764458285906379048752501209093138939617309086083224105173249 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (189273115286919209767240959064828178944032610506527501801812417225348341341267089506992535340828522873456279764458285906379048752501209093138939617309086083224105173249 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082P02AtanShifted.lo) = q11EdgeS005G031082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G031082P02AtanValue_exact : atanI q11EdgeS005G031082P02AtanArgument = q11EdgeS005G031082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G031082P02AtanArgument q11EdgeS005G031082P02AtanMagnitude q11EdgeS005G031082P02AtanPositive q11EdgeS005G031082P02AtanValue
    q11EdgeS005G031082P02AtanMagnitude_exact q11EdgeS005G031082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P02AtanArgument = N3.frac (-246119153383355349139) (211271702365625000000) := by simp only [q11EdgeS005G031082P02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-246119153383355349139 : Int) * 1 < (0 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G031082P02AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P02AtanPositive.lo = N3.frac (189273115286719362818305008458409071961178249180595673671840137393245556525141885297909649748016212889335229422358876588262130146766417297341036748725554040153724632831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7938072c180352ee
  have hBridge10 : q11EdgeS005G031082P02AtanPositive.hi = N3.frac (189273115286919209767240959064828178944032610506527501801812417225348341341267089506992535340828522873456279764458285906379048752501209093138939617309086083224105173249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0ebbcfc9634eceed
  have hBridge11 : (-q11EdgeS005G031082P02AtanPositive.hi) = N3.frac (-189273115286919209767240959064828178944032610506527501801812417225348341341267089506992535340828522873456279764458285906379048752501209093138939617309086083224105173249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (189273115286919209767240959064828178944032610506527501801812417225348341341267089506992535340828522873456279764458285906379048752501209093138939617309086083224105173249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-947161901882 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-189273115286919209767240959064828178944032610506527501801812417225348341341267089506992535340828522873456279764458285906379048752501209093138939617309086083224105173249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 75233277395214594165871467936764356247897950926024867228135016501897419355435041864199790212098958944879895901153360915536507661060441818271581415355914759969519435776 rfl
  have hInt14 : (-189273115286919209767240959064828178944032610506527501801812417225348341341267089506992535340828522873456279764458285906379048752501209093138939617309086083224105173249 : Int) * 1099511627776 < ((-947161901882 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 144484165493822702806916105838287481630923304287012047600694241695485189980715493070673941682424472056517610524415016159972014314679465699887545112644085240030480564223 rfl
  have hBridge15 : (rdn (-q11EdgeS005G031082P02AtanPositive.hi)) = N3.frac (-947161901882) 1099511627776 := root129_rdn_cert (-947161901882 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G031082P02AtanPositive.lo) = N3.frac (-189273115286719362818305008458409071961178249180595673671840137393245556525141885297909649748016212889335229422358876588262130146766417297341036748725554040153724632831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (189273115286719362818305008458409071961178249180595673671840137393245556525141885297909649748016212889335229422358876588262130146766417297341036748725554040153724632831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-947161901880 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-189273115286719362818305008458409071961178249180595673671840137393245556525141885297909649748016212889335229422358876588262130146766417297341036748725554040153724632831 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 75249878636811499622890527348199462585242722906275444352414672424994942968414689185567734609208302212045590046420367116789281639522914063531582991124963686719258886143 rfl
  have hInt19 : (-189273115286719362818305008458409071961178249180595673671840137393245556525141885297909649748016212889335229422358876588262130146766417297341036748725554040153724632831 : Int) * 1099511627776 ≤ (-947161901880 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 144467564252225797349897046426852375293578532306761470476414585772387666367735845749305997285315128789351916379148009958719240336216993454627543536875036313280741113856 rfl
  have hBridge20 : (rup (-q11EdgeS005G031082P02AtanPositive.lo)) = N3.frac (-947161901880) 1099511627776 := root129_rup_cert (-947161901880 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082P02AtanValue.lo = N3.frac (-473580950941) (549755813888) := by simp only [q11EdgeS005G031082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G031082P02AtanValue.hi = N3.frac (-118395237735) (137438953472) := by simp only [q11EdgeS005G031082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-947161901882 : Int) * 549755813888 = (-473580950941 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G031082P02AtanPositive.hi)) = q11EdgeS005G031082P02AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-947161901880 : Int) * 137438953472 = (-118395237735 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G031082P02AtanPositive.lo)) = q11EdgeS005G031082P02AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G031082P02 : EV := ⟨⟨((356406911135 : Rat) / 1099511627776), ((356406911137 : Rat) / 1099511627776)⟩, ⟨((-372904135611 : Rat) / 1099511627776), ((-186452067805 : Rat) / 549755813888)⟩, ⟨((-473580950941 : Rat) / 549755813888), ((-118395237735 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G031082P02AtU_exact : edge q11EdgeS005G031082P02U q11EdgeS005G031082Y = q11EdgeS005G031082P02 := by
  refine q11Edge082_exact q11EdgeS005G031082P02U q11EdgeS005G031082Y q11EdgeS005G031082P02LogArgument q11EdgeS005G031082P02AtanArgument q11EdgeS005G031082P02LogValue q11EdgeS005G031082P02AtanValue q11EdgeS005G031082P02
    q11EdgeS005G031082P02LogArgument_exact q11EdgeS005G031082P02AtanArgument_exact q11EdgeS005G031082P02LogValue_exact q11EdgeS005G031082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P02U = N3.frac (-246119153383355349139) (455325664616049445000) := by simp only [q11EdgeS005G031082P02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (455325664616049445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-246119153383355349139 : Int) * 1 < (0 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G031082P02U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91065132923209889 ≤ (42254340473125000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G031082P02LogValue.lo = N3.frac (-372904135611) (549755813888) := by simp only [q11EdgeS005G031082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G031082P02LogValue.hi = N3.frac (-186452067805) (274877906944) := by simp only [q11EdgeS005G031082P02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-372904135611 : Int) * (1099511627776 : Int) = (-372904135611 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P02LogValue.lo) = N3.frac (-372904135611) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-186452067805 : Int) * (549755813888 : Int) = (-186452067805 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P02LogValue.hi) = N3.frac (-186452067805) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G031082P02AtanValue.lo = N3.frac (-473580950941) (549755813888) := by simp only [q11EdgeS005G031082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G031082P02AtanValue.hi = N3.frac (-118395237735) (137438953472) := by simp only [q11EdgeS005G031082P02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-186452067805 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-736207881693 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P02LogValue.hi) - (1 : Rat)) = N3.frac (-736207881693) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (250317931335090785663225692160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-246119153383355349139 : Int) * (-736207881693 : Int) * (250317931335090785663225692160000 : Int) = (181194860556434595554303621412327 : Int) * 455325664616049445000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P02LogValue.hi) - (1 : Rat))) = N3.frac (181194860556434595554303621412327) (250317931335090785663225692160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42254340473125000 : Int) * (-473580950941 : Int) * (6257948283377269641580642304 : Int) = (-2501356342830915169245078125 : Int) * 91065132923209889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G031082Y * q11EdgeS005G031082P02AtanValue.lo) = N3.frac (-2501356342830915169245078125) (6257948283377269641580642304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (250317931335090785663225692160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (250317931335090785663225692160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((181194860556434595554303621412327 : Int) * 6257948283377269641580642304 + (-2501356342830915169245078125 : Int) * 250317931335090785663225692160000) * (250317931335090785663225692160000 : Int) = (81140606843197988784500496412327 : Int) * 250317931335090785663225692160000 * 6257948283377269641580642304 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P02AtanValue.lo)) = N3.frac (81140606843197988784500496412327) (250317931335090785663225692160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-372904135611 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1472415763387 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P02LogValue.lo) - (1 : Rat)) = N3.frac (-1472415763387) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-246119153383355349139 : Int) * (-1472415763387 : Int) * (500635862670181571326451384320000 : Int) = (362389721113115310261990598173793 : Int) * 455325664616049445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P02LogValue.lo) - (1 : Rat))) = N3.frac (362389721113115310261990598173793) (500635862670181571326451384320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (42254340473125000 : Int) * (-118395237735 : Int) * (1564487070844317410395160576 : Int) = (-625339085706408344171484375 : Int) * 91065132923209889 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G031082Y * q11EdgeS005G031082P02AtanValue.hi) = N3.frac (-625339085706408344171484375) (1564487070844317410395160576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1564487070844317410395160576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (500635862670181571326451384320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((362389721113115310261990598173793 : Int) * 1564487070844317410395160576 + (-625339085706408344171484375 : Int) * 500635862670181571326451384320000) * (500635862670181571326451384320000 : Int) = (162281213687064640127115598173793 : Int) * 500635862670181571326451384320000 * 1564487070844317410395160576 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P02AtanValue.hi)) = N3.frac (162281213687064640127115598173793) (500635862670181571326451384320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (250317931335090785663225692160000 : Nat) := by decide +kernel
  have hInt79 : (356406911135 : Int) * 250317931335090785663225692160000 ≤ (81140606843197988784500496412327 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (81140606843197988784500496412327 : Int) * 1099511627776 < ((356406911135 : Int)+1) * 250317931335090785663225692160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P02AtanValue.lo))) = N3.frac (356406911135) 1099511627776 := root129_rdn_cert (356406911135 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (500635862670181571326451384320000 : Nat) := by decide +kernel
  have hInt83 : ((356406911137 : Int)-1) * 500635862670181571326451384320000 < (162281213687064640127115598173793 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (162281213687064640127115598173793 : Int) * 1099511627776 ≤ (356406911137 : Int) * 500635862670181571326451384320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P02AtanValue.hi))) = N3.frac (356406911137) 1099511627776 := root129_rup_cert (356406911137 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G031082P02.g.lo = N3.frac (356406911135) (1099511627776) := by simp only [q11EdgeS005G031082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (356406911135 : Int) * 1099511627776 = (356406911135 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P02AtanValue.lo))) = q11EdgeS005G031082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G031082P02.g.hi = N3.frac (356406911137) (1099511627776) := by simp only [q11EdgeS005G031082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (356406911137 : Int) * 1099511627776 = (356406911137 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P02AtanValue.hi))) = q11EdgeS005G031082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G031082P02.l.lo = N3.frac (-372904135611) (1099511627776) := by simp only [q11EdgeS005G031082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-372904135611 : Int) * 1099511627776 = (-372904135611 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P02LogValue.lo) = q11EdgeS005G031082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G031082P02.l.hi = N3.frac (-186452067805) (549755813888) := by simp only [q11EdgeS005G031082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-186452067805 : Int) * 549755813888 = (-186452067805 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P02LogValue.hi) = q11EdgeS005G031082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G031082P02.a.lo = N3.frac (-473580950941) (549755813888) := by simp only [q11EdgeS005G031082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-473580950941 : Int) * 549755813888 = (-473580950941 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G031082P02AtanValue.lo = q11EdgeS005G031082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G031082P02.a.hi = N3.frac (-118395237735) (137438953472) := by simp only [q11EdgeS005G031082P02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-118395237735 : Int) * 137438953472 = (-118395237735 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G031082P02AtanValue.hi = q11EdgeS005G031082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G031082P02_exact : edge (q11EdgeS005G031082X - pinnedEdge 2) q11EdgeS005G031082Y = q11EdgeS005G031082P02 := by
  rw [q11EdgeS005G031082P02U_exact]
  exact q11EdgeS005G031082P02AtU_exact

end Li2Lean.P0.Q11Data
end
