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

def q11EdgeS005G031082F02U : Rat := ((1119857840464792985861 : Rat) / 455325664616049445000)
def q11EdgeS005G031082F02LogArgument : Rat := ((1298717315070938974824114160810583745911321 : Rat) / 207321460858047141582429878684808025000000)
def q11EdgeS005G031082F02AtanArgument : Rat := ((1119857840464792985861 : Rat) / 211271702365625000000)
theorem q11EdgeS005G031082F02U_exact : q11EdgeS005G031082X + frequencyEdge 2 = q11EdgeS005G031082F02U := by
  have hBridge1 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-18456321075330626639 : Int) * 2 + (5 : Int) * 455325664616049445000) * (455325664616049445000 : Int) = (1119857840464792985861 : Int) * 455325664616049445000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082X + frequencyEdge 2) = N3.frac (1119857840464792985861) (455325664616049445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G031082F02U = N3.frac (1119857840464792985861) (455325664616049445000) := by simp only [q11EdgeS005G031082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1119857840464792985861 : Int) * 455325664616049445000 = (1119857840464792985861 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G031082X + frequencyEdge 2) = q11EdgeS005G031082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G031082F02LogArgument_exact : q11EdgeS005G031082F02U ^ 2 + q11EdgeS005G031082Y ^ 2 = q11EdgeS005G031082F02LogArgument := by
  have hBridge1 : q11EdgeS005G031082F02U = N3.frac (1119857840464792985861) (455325664616049445000) := by simp only [q11EdgeS005G031082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1119857840464792985861 : Int) * (1119857840464792985861 : Int) * (207321460858047141582429878684808025000000 : Int) = (1254081582850469738602932520185583745911321 : Int) * 455325664616049445000 * 455325664616049445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F02U * q11EdgeS005G031082F02U) = N3.frac (1254081582850469738602932520185583745911321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F02U ^ 2) = (q11EdgeS005G031082F02U * q11EdgeS005G031082F02U) := pow_two q11EdgeS005G031082F02U
  have hBridge8 : (q11EdgeS005G031082F02U ^ 2) = N3.frac (1254081582850469738602932520185583745911321) (207321460858047141582429878684808025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1254081582850469738602932520185583745911321 : Int) * 8292858434321885663297195147392321 + (1785429288818769448847265625000000 : Int) * 207321460858047141582429878684808025000000) * (207321460858047141582429878684808025000000 : Int) = (1298717315070938974824114160810583745911321 : Int) * 207321460858047141582429878684808025000000 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G031082F02U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = N3.frac (1298717315070938974824114160810583745911321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082F02LogArgument = N3.frac (1298717315070938974824114160810583745911321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1298717315070938974824114160810583745911321 : Int) * 207321460858047141582429878684808025000000 = (1298717315070938974824114160810583745911321 : Int) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G031082F02U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = q11EdgeS005G031082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G031082F02AtanArgument_exact : q11EdgeS005G031082F02U / q11EdgeS005G031082Y = q11EdgeS005G031082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G031082F02U = N3.frac (1119857840464792985861) (455325664616049445000) := by simp only [q11EdgeS005G031082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42254340473125000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1119857840464792985861 : Int) * 91065132923209889 * (211271702365625000000 : Int) = (1119857840464792985861 : Int) * 455325664616049445000 * (42254340473125000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F02U / q11EdgeS005G031082Y) = N3.frac (1119857840464792985861) (211271702365625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G031082F02AtanArgument = N3.frac (1119857840464792985861) (211271702365625000000) := by simp only [q11EdgeS005G031082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1119857840464792985861 : Int) * 211271702365625000000 = (1119857840464792985861 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082F02U / q11EdgeS005G031082Y) = q11EdgeS005G031082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G031082F02LogK : Int := 3
def q11EdgeS005G031082F02LogDown : Rat := ((430477259567 : Rat) / 549755813888)
def q11EdgeS005G031082F02LogUp : Rat := ((860954519135 : Rat) / 1099511627776)
def q11EdgeS005G031082F02LogY : Rat := ((-119278554321 : Rat) / 980233073455)
theorem q11EdgeS005G031082F02LogK_exact : logRed q11EdgeS005G031082F02LogArgument = q11EdgeS005G031082F02LogK := by
  have hBridge1 : q11EdgeS005G031082F02LogArgument = N3.frac (1298717315070938974824114160810583745911321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (207321460858047141582429878684808025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-82935534489063246949704282167856165176919 : Int) * 1298717315070938974824114160810583745911321 + (519530463608677314313847768177849605461394 : Int) * 207321460858047141582429878684808025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G031082F02LogArgument.num = (1298717315070938974824114160810583745911321 : Int) ∧ q11EdgeS005G031082F02LogArgument.den = (207321460858047141582429878684808025000000 : Nat) := N3.canonical hInt2 (-82935534489063246949704282167856165176919) (519530463608677314313847768177849605461394) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1298717315070938974824114160810583745911321 := by decide +kernel
  have hInt6 : (1298717315070938974824114160810583745911321 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1298717315070938974824114160810583745911321 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 207321460858047141582429878684808025000000 := by decide +kernel
  have hInt9 : (207321460858047141582429878684808025000000 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 207321460858047141582429878684808025000000 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (829285843432188566329719514739232100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1298717315070938974824114160810583745911321 : Int) * 1 * (829285843432188566329719514739232100000000 : Int) = (1298717315070938974824114160810583745911321 : Int) * 207321460858047141582429878684808025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082F02LogArgument / pow2z (2 : Int)) = N3.frac (1298717315070938974824114160810583745911321) (829285843432188566329719514739232100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (829285843432188566329719514739232100000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 829285843432188566329719514739232100000000 < (1298717315070938974824114160810583745911321 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G031082F02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (139 : Int) - 137 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G031082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G031082F02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1298717315070938974824114160810583745911321 : Int) - (Nat.log2 207321460858047141582429878684808025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G031082F02LogArgument (2) he hBridge42
theorem q11EdgeS005G031082F02LogDown_exact : rdn (q11EdgeS005G031082F02LogArgument / pow2z q11EdgeS005G031082F02LogK) = q11EdgeS005G031082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G031082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G031082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F02LogArgument = N3.frac (1298717315070938974824114160810583745911321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1658571686864377132659439029478464200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1298717315070938974824114160810583745911321 : Int) * 1 * (1658571686864377132659439029478464200000000 : Int) = (1298717315070938974824114160810583745911321 : Int) * 207321460858047141582429878684808025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F02LogArgument / pow2z q11EdgeS005G031082F02LogK) = N3.frac (1298717315070938974824114160810583745911321) (1658571686864377132659439029478464200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1658571686864377132659439029478464200000000 : Nat) := by decide +kernel
  have hInt17 : (860954519134 : Int) * 1658571686864377132659439029478464200000000 ≤ (1298717315070938974824114160810583745911321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1298717315070938974824114160810583745911321 : Int) * 1099511627776 < ((860954519134 : Int)+1) * 1658571686864377132659439029478464200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G031082F02LogArgument / pow2z q11EdgeS005G031082F02LogK)) = N3.frac (860954519134) 1099511627776 := root129_rdn_cert (860954519134 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082F02LogDown = N3.frac (430477259567) (549755813888) := by simp only [q11EdgeS005G031082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (860954519134 : Int) * 549755813888 = (430477259567 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G031082F02LogArgument / pow2z q11EdgeS005G031082F02LogK)) = q11EdgeS005G031082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082F02LogUp_exact : rup (q11EdgeS005G031082F02LogArgument / pow2z q11EdgeS005G031082F02LogK) = q11EdgeS005G031082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G031082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G031082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F02LogArgument = N3.frac (1298717315070938974824114160810583745911321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1658571686864377132659439029478464200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1298717315070938974824114160810583745911321 : Int) * 1 * (1658571686864377132659439029478464200000000 : Int) = (1298717315070938974824114160810583745911321 : Int) * 207321460858047141582429878684808025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F02LogArgument / pow2z q11EdgeS005G031082F02LogK) = N3.frac (1298717315070938974824114160810583745911321) (1658571686864377132659439029478464200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1658571686864377132659439029478464200000000 : Nat) := by decide +kernel
  have hInt17 : ((860954519135 : Int)-1) * 1658571686864377132659439029478464200000000 < (1298717315070938974824114160810583745911321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1298717315070938974824114160810583745911321 : Int) * 1099511627776 ≤ (860954519135 : Int) * 1658571686864377132659439029478464200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G031082F02LogArgument / pow2z q11EdgeS005G031082F02LogK)) = N3.frac (860954519135) 1099511627776 := root129_rup_cert (860954519135 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082F02LogUp = N3.frac (860954519135) (1099511627776) := by simp only [q11EdgeS005G031082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (860954519135 : Int) * 1099511627776 = (860954519135 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G031082F02LogArgument / pow2z q11EdgeS005G031082F02LogK)) = q11EdgeS005G031082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082F02LogY_exact : logCoordinate q11EdgeS005G031082F02LogDown = q11EdgeS005G031082F02LogY := by
  have hBridge1 : q11EdgeS005G031082F02LogDown = N3.frac (430477259567) (549755813888) := by simp only [q11EdgeS005G031082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((430477259567 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-119278554321 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082F02LogDown - (1 : Rat)) = N3.frac (-119278554321) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((430477259567 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (980233073455 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082F02LogDown + (1 : Rat)) = N3.frac (980233073455) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-119278554321 : Int) * 549755813888 * (980233073455 : Int) = (-119278554321 : Int) * 549755813888 * (980233073455 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G031082F02LogDown - (1 : Rat)) / (q11EdgeS005G031082F02LogDown + (1 : Rat))) = N3.frac (-119278554321) (980233073455) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G031082F02LogDown = ((q11EdgeS005G031082F02LogDown - (1 : Rat)) / (q11EdgeS005G031082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G031082F02LogDown = N3.frac (-119278554321) (980233073455) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G031082F02LogY = N3.frac (-119278554321) (980233073455) := by simp only [q11EdgeS005G031082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-119278554321 : Int) * 980233073455 = (-119278554321 : Int) * 980233073455 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G031082F02LogDown = q11EdgeS005G031082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G031082F02LogH0 : Rat := ((63378455216368912882183416054464346844323473609320268205394722342988714266432216238412396577317682936269774545250031752732 : Rat) / 63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125)
def q11EdgeS005G031082F02LogH1 : Rat := ((66222834824650862260531982791726416667030359992610581871704572488092478885454549852409712396489581 : Rat) / 196900488424614715704185424179564638189861087118737400987309104420712208701400867986262830527734375)
def q11EdgeS005G031082F02LogH2 : Rat := ((13807624254436110239251117618169957970549153682684104610952222492986754272 : Rat) / 68307255351077560181090452207642518526819785489122910062605720323318078125)
def q11EdgeS005G031082F02LogH3 : Rat := ((10274080736391036224448048202655134989295864062967 : Rat) / 71089937423649800043159456900347479164282915498125)
def q11EdgeS005G031082F02LogH4 : Rat := ((10697472022933559411946644 : Rat) / 95124830951208507138065475)
def q11EdgeS005G031082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082F02LogP1 : Rat := ((14227373520907747771041 : Rat) / 960856878295035425637025)
def q11EdgeS005G031082F02LogP2 : Rat := ((202418157303426923601919498484469903758223681 : Rat) / 923245940566880520041031907796720508627050850625)
def q11EdgeS005G031082F02LogP3 : Rat := ((2879878731369715449219424798920097459905094213987302455401252221921 : Rat) / 887107212351656625728447431268084656192464746611985844968905458744390625)
def q11EdgeS005G031082F02LogP4 : Rat := ((40973110406114886411428591057706474081412837226275495710354836525966791947649036429189761 : Rat) / 852383066773223877507296208569543888267796913933928142802203915241178392646757004269536062890625)
def q11EdgeS005G031082F02LogP5 : Rat := ((582939746061188630651534552221865084079631480994219976854651321182740687954971414454233560685277135377369511201 : Rat) / 819018132651268629847945865619094804430265561055844565309242066147884785638040085628923585099687360481313485853525390625)
def q11EdgeS005G031082F02LogP6 : Rat := ((8293701507395641678594953574319401963612716548232658103578076034422584291674021901693732031234726493947519319060619577706539432930241 : Rat) / 786959206206327201786243322100301763739695774493416343137469905316677935061805662485869540881091263738310427921376441797303043447179902587890625)
theorem q11EdgeS005G031082F02LogH6_exact : hsum (q11EdgeS005G031082F02LogY ^ 2) 6 0 = q11EdgeS005G031082F02LogH6 := by
  have hBridge1 : q11EdgeS005G031082F02LogY = N3.frac (-119278554321) (980233073455) := by simp only [q11EdgeS005G031082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-119278554321 : Int) * (-119278554321 : Int) * (960856878295035425637025 : Int) = (14227373520907747771041 : Int) * 980233073455 * 980233073455 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) = N3.frac (14227373520907747771041) (960856878295035425637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F02LogY ^ 2) = (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) := pow_two q11EdgeS005G031082F02LogY
  have hBridge8 : (q11EdgeS005G031082F02LogY ^ 2) = N3.frac (14227373520907747771041) (960856878295035425637025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G031082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G031082F02LogH5_exact : hsum (q11EdgeS005G031082F02LogY ^ 2) 5 1 = q11EdgeS005G031082F02LogH5 := by
  have hBridge1 : q11EdgeS005G031082F02LogY = N3.frac (-119278554321) (980233073455) := by simp only [q11EdgeS005G031082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-119278554321 : Int) * (-119278554321 : Int) * (960856878295035425637025 : Int) = (14227373520907747771041 : Int) * 980233073455 * 980233073455 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) = N3.frac (14227373520907747771041) (960856878295035425637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F02LogY ^ 2) = (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) := pow_two q11EdgeS005G031082F02LogY
  have hBridge8 : (q11EdgeS005G031082F02LogY ^ 2) = N3.frac (14227373520907747771041) (960856878295035425637025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14227373520907747771041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 960856878295035425637025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH6)) = q11EdgeS005G031082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F02LogY ^ 2) 5 0 q11EdgeS005G031082F02LogH6 q11EdgeS005G031082F02LogH5 q11EdgeS005G031082F02LogH6_exact hBridge32
theorem q11EdgeS005G031082F02LogH4_exact : hsum (q11EdgeS005G031082F02LogY ^ 2) 4 2 = q11EdgeS005G031082F02LogH4 := by
  have hBridge1 : q11EdgeS005G031082F02LogY = N3.frac (-119278554321) (980233073455) := by simp only [q11EdgeS005G031082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-119278554321 : Int) * (-119278554321 : Int) * (960856878295035425637025 : Int) = (14227373520907747771041 : Int) * 980233073455 * 980233073455 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) = N3.frac (14227373520907747771041) (960856878295035425637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F02LogY ^ 2) = (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) := pow_two q11EdgeS005G031082F02LogY
  have hBridge8 : (q11EdgeS005G031082F02LogY ^ 2) = N3.frac (14227373520907747771041) (960856878295035425637025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F02LogH4 = N3.frac (10697472022933559411946644) (95124830951208507138065475) := by simp only [q11EdgeS005G031082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10569425661245389682007275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14227373520907747771041 : Int) * (1 : Int) * (10569425661245389682007275 : Int) = (14227373520907747771041 : Int) * 960856878295035425637025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH5) = N3.frac (14227373520907747771041) (10569425661245389682007275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10569425661245389682007275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (95124830951208507138065475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10569425661245389682007275 + (14227373520907747771041 : Int) * 9) * (95124830951208507138065475 : Int) = (10697472022933559411946644 : Int) * 9 * 10569425661245389682007275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH5)) = N3.frac (10697472022933559411946644) (95124830951208507138065475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95124830951208507138065475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (95124830951208507138065475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10697472022933559411946644 : Int) * 95124830951208507138065475 = (10697472022933559411946644 : Int) * 95124830951208507138065475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH5)) = q11EdgeS005G031082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F02LogY ^ 2) 4 1 q11EdgeS005G031082F02LogH5 q11EdgeS005G031082F02LogH4 q11EdgeS005G031082F02LogH5_exact hBridge32
theorem q11EdgeS005G031082F02LogH3_exact : hsum (q11EdgeS005G031082F02LogY ^ 2) 3 3 = q11EdgeS005G031082F02LogH3 := by
  have hBridge1 : q11EdgeS005G031082F02LogY = N3.frac (-119278554321) (980233073455) := by simp only [q11EdgeS005G031082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-119278554321 : Int) * (-119278554321 : Int) * (960856878295035425637025 : Int) = (14227373520907747771041 : Int) * 980233073455 * 980233073455 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) = N3.frac (14227373520907747771041) (960856878295035425637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F02LogY ^ 2) = (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) := pow_two q11EdgeS005G031082F02LogY
  have hBridge8 : (q11EdgeS005G031082F02LogY ^ 2) = N3.frac (14227373520907747771041) (960856878295035425637025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F02LogH3 = N3.frac (10274080736391036224448048202655134989295864062967) (71089937423649800043159456900347479164282915498125) := by simp only [q11EdgeS005G031082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F02LogH4 = N3.frac (10697472022933559411946644) (95124830951208507138065475) := by simp only [q11EdgeS005G031082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (95124830951208507138065475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10155705346235685720451350985763925594897559356875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14227373520907747771041 : Int) * (10697472022933559411946644 : Int) * (10155705346235685720451350985763925594897559356875 : Int) = (16910770022192929142385316698744199199757815156 : Int) * 960856878295035425637025 * 95124830951208507138065475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH4) = N3.frac (16910770022192929142385316698744199199757815156) (10155705346235685720451350985763925594897559356875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10155705346235685720451350985763925594897559356875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (71089937423649800043159456900347479164282915498125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10155705346235685720451350985763925594897559356875 + (16910770022192929142385316698744199199757815156 : Int) * 7) * (71089937423649800043159456900347479164282915498125 : Int) = (10274080736391036224448048202655134989295864062967 : Int) * 7 * 10155705346235685720451350985763925594897559356875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH4)) = N3.frac (10274080736391036224448048202655134989295864062967) (71089937423649800043159456900347479164282915498125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71089937423649800043159456900347479164282915498125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (71089937423649800043159456900347479164282915498125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10274080736391036224448048202655134989295864062967 : Int) * 71089937423649800043159456900347479164282915498125 = (10274080736391036224448048202655134989295864062967 : Int) * 71089937423649800043159456900347479164282915498125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH4)) = q11EdgeS005G031082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F02LogY ^ 2) 3 2 q11EdgeS005G031082F02LogH4 q11EdgeS005G031082F02LogH3 q11EdgeS005G031082F02LogH4_exact hBridge32
theorem q11EdgeS005G031082F02LogH2_exact : hsum (q11EdgeS005G031082F02LogY ^ 2) 2 4 = q11EdgeS005G031082F02LogH2 := by
  have hBridge1 : q11EdgeS005G031082F02LogY = N3.frac (-119278554321) (980233073455) := by simp only [q11EdgeS005G031082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-119278554321 : Int) * (-119278554321 : Int) * (960856878295035425637025 : Int) = (14227373520907747771041 : Int) * 980233073455 * 980233073455 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) = N3.frac (14227373520907747771041) (960856878295035425637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F02LogY ^ 2) = (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) := pow_two q11EdgeS005G031082F02LogY
  have hBridge8 : (q11EdgeS005G031082F02LogY ^ 2) = N3.frac (14227373520907747771041) (960856878295035425637025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F02LogH2 = N3.frac (13807624254436110239251117618169957970549153682684104610952222492986754272) (68307255351077560181090452207642518526819785489122910062605720323318078125) := by simp only [q11EdgeS005G031082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F02LogH3 = N3.frac (10274080736391036224448048202655134989295864062967) (71089937423649800043159456900347479164282915498125) := by simp only [q11EdgeS005G031082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (71089937423649800043159456900347479164282915498125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (68307255351077560181090452207642518526819785489122910062605720323318078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14227373520907747771041 : Int) * (10274080736391036224448048202655134989295864062967 : Int) * (68307255351077560181090452207642518526819785489122910062605720323318078125 : Int) = (146173184220598203033027176641454265185196584859522598431078428323138647 : Int) * 960856878295035425637025 * 71089937423649800043159456900347479164282915498125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH3) = N3.frac (146173184220598203033027176641454265185196584859522598431078428323138647) (68307255351077560181090452207642518526819785489122910062605720323318078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (68307255351077560181090452207642518526819785489122910062605720323318078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68307255351077560181090452207642518526819785489122910062605720323318078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 68307255351077560181090452207642518526819785489122910062605720323318078125 + (146173184220598203033027176641454265185196584859522598431078428323138647 : Int) * 5) * (68307255351077560181090452207642518526819785489122910062605720323318078125 : Int) = (13807624254436110239251117618169957970549153682684104610952222492986754272 : Int) * 5 * 68307255351077560181090452207642518526819785489122910062605720323318078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH3)) = N3.frac (13807624254436110239251117618169957970549153682684104610952222492986754272) (68307255351077560181090452207642518526819785489122910062605720323318078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68307255351077560181090452207642518526819785489122910062605720323318078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (68307255351077560181090452207642518526819785489122910062605720323318078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13807624254436110239251117618169957970549153682684104610952222492986754272 : Int) * 68307255351077560181090452207642518526819785489122910062605720323318078125 = (13807624254436110239251117618169957970549153682684104610952222492986754272 : Int) * 68307255351077560181090452207642518526819785489122910062605720323318078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH3)) = q11EdgeS005G031082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F02LogY ^ 2) 2 3 q11EdgeS005G031082F02LogH3 q11EdgeS005G031082F02LogH2 q11EdgeS005G031082F02LogH3_exact hBridge32
theorem q11EdgeS005G031082F02LogH1_exact : hsum (q11EdgeS005G031082F02LogY ^ 2) 1 5 = q11EdgeS005G031082F02LogH1 := by
  have hBridge1 : q11EdgeS005G031082F02LogY = N3.frac (-119278554321) (980233073455) := by simp only [q11EdgeS005G031082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-119278554321 : Int) * (-119278554321 : Int) * (960856878295035425637025 : Int) = (14227373520907747771041 : Int) * 980233073455 * 980233073455 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) = N3.frac (14227373520907747771041) (960856878295035425637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F02LogY ^ 2) = (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) := pow_two q11EdgeS005G031082F02LogY
  have hBridge8 : (q11EdgeS005G031082F02LogY ^ 2) = N3.frac (14227373520907747771041) (960856878295035425637025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F02LogH1 = N3.frac (66222834824650862260531982791726416667030359992610581871704572488092478885454549852409712396489581) (196900488424614715704185424179564638189861087118737400987309104420712208701400867986262830527734375) := by simp only [q11EdgeS005G031082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F02LogH2 = N3.frac (13807624254436110239251117618169957970549153682684104610952222492986754272) (68307255351077560181090452207642518526819785489122910062605720323318078125) := by simp only [q11EdgeS005G031082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (68307255351077560181090452207642518526819785489122910062605720323318078125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65633496141538238568061808059854879396620362372912466995769701473570736233800289328754276842578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14227373520907747771041 : Int) * (13807624254436110239251117618169957970549153682684104610952222492986754272 : Int) * (65633496141538238568061808059854879396620362372912466995769701473570736233800289328754276842578125 : Int) = (196446227704207897490058243957179090136665873232704958644957004840580883884753507885145184637152 : Int) * 960856878295035425637025 * 68307255351077560181090452207642518526819785489122910062605720323318078125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH2) = N3.frac (196446227704207897490058243957179090136665873232704958644957004840580883884753507885145184637152) (65633496141538238568061808059854879396620362372912466995769701473570736233800289328754276842578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65633496141538238568061808059854879396620362372912466995769701473570736233800289328754276842578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (196900488424614715704185424179564638189861087118737400987309104420712208701400867986262830527734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 65633496141538238568061808059854879396620362372912466995769701473570736233800289328754276842578125 + (196446227704207897490058243957179090136665873232704958644957004840580883884753507885145184637152 : Int) * 3) * (196900488424614715704185424179564638189861087118737400987309104420712208701400867986262830527734375 : Int) = (66222834824650862260531982791726416667030359992610581871704572488092478885454549852409712396489581 : Int) * 3 * 65633496141538238568061808059854879396620362372912466995769701473570736233800289328754276842578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH2)) = N3.frac (66222834824650862260531982791726416667030359992610581871704572488092478885454549852409712396489581) (196900488424614715704185424179564638189861087118737400987309104420712208701400867986262830527734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (196900488424614715704185424179564638189861087118737400987309104420712208701400867986262830527734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (196900488424614715704185424179564638189861087118737400987309104420712208701400867986262830527734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (66222834824650862260531982791726416667030359992610581871704572488092478885454549852409712396489581 : Int) * 196900488424614715704185424179564638189861087118737400987309104420712208701400867986262830527734375 = (66222834824650862260531982791726416667030359992610581871704572488092478885454549852409712396489581 : Int) * 196900488424614715704185424179564638189861087118737400987309104420712208701400867986262830527734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH2)) = q11EdgeS005G031082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F02LogY ^ 2) 1 4 q11EdgeS005G031082F02LogH2 q11EdgeS005G031082F02LogH1 q11EdgeS005G031082F02LogH2_exact hBridge32
theorem q11EdgeS005G031082F02LogH0_exact : hsum (q11EdgeS005G031082F02LogY ^ 2) 0 6 = q11EdgeS005G031082F02LogH0 := by
  have hBridge1 : q11EdgeS005G031082F02LogY = N3.frac (-119278554321) (980233073455) := by simp only [q11EdgeS005G031082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-119278554321 : Int) * (-119278554321 : Int) * (960856878295035425637025 : Int) = (14227373520907747771041 : Int) * 980233073455 * 980233073455 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) = N3.frac (14227373520907747771041) (960856878295035425637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F02LogY ^ 2) = (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) := pow_two q11EdgeS005G031082F02LogY
  have hBridge8 : (q11EdgeS005G031082F02LogY ^ 2) = N3.frac (14227373520907747771041) (960856878295035425637025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082F02LogH0 = N3.frac (63378455216368912882183416054464346844323473609320268205394722342988714266432216238412396577317682936269774545250031752732) (63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125) := by simp only [q11EdgeS005G031082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082F02LogH1 = N3.frac (66222834824650862260531982791726416667030359992610581871704572488092478885454549852409712396489581) (196900488424614715704185424179564638189861087118737400987309104420712208701400867986262830527734375) := by simp only [q11EdgeS005G031082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (196900488424614715704185424179564638189861087118737400987309104420712208701400867986262830527734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (14227373520907747771041 : Int) * (66222834824650862260531982791726416667030359992610581871704572488092478885454549852409712396489581 : Int) * (63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125 : Int) = (314059002221228383891584401794046903193025408020236676583083249601585772303129644985280524641756179208636134528576674607 : Int) * 960856878295035425637025 * 196900488424614715704185424179564638189861087118737400987309104420712208701400867986262830527734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH1) = N3.frac (314059002221228383891584401794046903193025408020236676583083249601585772303129644985280524641756179208636134528576674607) (63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125 + (314059002221228383891584401794046903193025408020236676583083249601585772303129644985280524641756179208636134528576674607 : Int) * 1) * (63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125 : Int) = (63378455216368912882183416054464346844323473609320268205394722342988714266432216238412396577317682936269774545250031752732 : Int) * 1 * 63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH1)) = N3.frac (63378455216368912882183416054464346844323473609320268205394722342988714266432216238412396577317682936269774545250031752732) (63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (63378455216368912882183416054464346844323473609320268205394722342988714266432216238412396577317682936269774545250031752732 : Int) * 63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125 = (63378455216368912882183416054464346844323473609320268205394722342988714266432216238412396577317682936269774545250031752732 : Int) * 63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082F02LogY ^ 2) * q11EdgeS005G031082F02LogH1)) = q11EdgeS005G031082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082F02LogY ^ 2) 0 5 q11EdgeS005G031082F02LogH1 q11EdgeS005G031082F02LogH0 q11EdgeS005G031082F02LogH1_exact hBridge32
theorem q11EdgeS005G031082F02LogP0_exact : (q11EdgeS005G031082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G031082F02LogP0 := by
  have hBridge1 : q11EdgeS005G031082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G031082F02LogP1_exact : (q11EdgeS005G031082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G031082F02LogP1 := by
  have hBridge1 : q11EdgeS005G031082F02LogP1 = N3.frac (14227373520907747771041) (960856878295035425637025) := by simp only [q11EdgeS005G031082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F02LogY = N3.frac (-119278554321) (980233073455) := by simp only [q11EdgeS005G031082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-119278554321 : Int) * (-119278554321 : Int) * (960856878295035425637025 : Int) = (14227373520907747771041 : Int) * 980233073455 * 980233073455 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) = N3.frac (14227373520907747771041) (960856878295035425637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F02LogY ^ 2) = (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) := pow_two q11EdgeS005G031082F02LogY
  have hBridge10 : (q11EdgeS005G031082F02LogY ^ 2) = N3.frac (14227373520907747771041) (960856878295035425637025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (14227373520907747771041 : Int) * (960856878295035425637025 : Int) = (14227373520907747771041 : Int) * 1 * 960856878295035425637025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F02LogP0 * (q11EdgeS005G031082F02LogY ^ 2)) = N3.frac (14227373520907747771041) (960856878295035425637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (14227373520907747771041 : Int) * 960856878295035425637025 = (14227373520907747771041 : Int) * 960856878295035425637025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F02LogP0 * (q11EdgeS005G031082F02LogY ^ 2)) = q11EdgeS005G031082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F02LogY ^ 2) 0 q11EdgeS005G031082F02LogP0 q11EdgeS005G031082F02LogP1 q11EdgeS005G031082F02LogP0_exact hBridge19
theorem q11EdgeS005G031082F02LogP2_exact : (q11EdgeS005G031082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G031082F02LogP2 := by
  have hBridge1 : q11EdgeS005G031082F02LogP2 = N3.frac (202418157303426923601919498484469903758223681) (923245940566880520041031907796720508627050850625) := by simp only [q11EdgeS005G031082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F02LogP1 = N3.frac (14227373520907747771041) (960856878295035425637025) := by simp only [q11EdgeS005G031082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F02LogY = N3.frac (-119278554321) (980233073455) := by simp only [q11EdgeS005G031082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-119278554321 : Int) * (-119278554321 : Int) * (960856878295035425637025 : Int) = (14227373520907747771041 : Int) * 980233073455 * 980233073455 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) = N3.frac (14227373520907747771041) (960856878295035425637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F02LogY ^ 2) = (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) := pow_two q11EdgeS005G031082F02LogY
  have hBridge10 : (q11EdgeS005G031082F02LogY ^ 2) = N3.frac (14227373520907747771041) (960856878295035425637025) := hBridge9.trans hBridge8
  have hInt11 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (923245940566880520041031907796720508627050850625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (14227373520907747771041 : Int) * (14227373520907747771041 : Int) * (923245940566880520041031907796720508627050850625 : Int) = (202418157303426923601919498484469903758223681 : Int) * 960856878295035425637025 * 960856878295035425637025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F02LogP1 * (q11EdgeS005G031082F02LogY ^ 2)) = N3.frac (202418157303426923601919498484469903758223681) (923245940566880520041031907796720508627050850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (923245940566880520041031907796720508627050850625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (923245940566880520041031907796720508627050850625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (202418157303426923601919498484469903758223681 : Int) * 923245940566880520041031907796720508627050850625 = (202418157303426923601919498484469903758223681 : Int) * 923245940566880520041031907796720508627050850625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F02LogP1 * (q11EdgeS005G031082F02LogY ^ 2)) = q11EdgeS005G031082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F02LogY ^ 2) 1 q11EdgeS005G031082F02LogP1 q11EdgeS005G031082F02LogP2 q11EdgeS005G031082F02LogP1_exact hBridge19
theorem q11EdgeS005G031082F02LogP3_exact : (q11EdgeS005G031082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G031082F02LogP3 := by
  have hBridge1 : q11EdgeS005G031082F02LogP3 = N3.frac (2879878731369715449219424798920097459905094213987302455401252221921) (887107212351656625728447431268084656192464746611985844968905458744390625) := by simp only [q11EdgeS005G031082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F02LogP2 = N3.frac (202418157303426923601919498484469903758223681) (923245940566880520041031907796720508627050850625) := by simp only [q11EdgeS005G031082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F02LogY = N3.frac (-119278554321) (980233073455) := by simp only [q11EdgeS005G031082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-119278554321 : Int) * (-119278554321 : Int) * (960856878295035425637025 : Int) = (14227373520907747771041 : Int) * 980233073455 * 980233073455 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) = N3.frac (14227373520907747771041) (960856878295035425637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F02LogY ^ 2) = (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) := pow_two q11EdgeS005G031082F02LogY
  have hBridge10 : (q11EdgeS005G031082F02LogY ^ 2) = N3.frac (14227373520907747771041) (960856878295035425637025) := hBridge9.trans hBridge8
  have hInt11 : (923245940566880520041031907796720508627050850625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (887107212351656625728447431268084656192464746611985844968905458744390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (202418157303426923601919498484469903758223681 : Int) * (14227373520907747771041 : Int) * (887107212351656625728447431268084656192464746611985844968905458744390625 : Int) = (2879878731369715449219424798920097459905094213987302455401252221921 : Int) * 923245940566880520041031907796720508627050850625 * 960856878295035425637025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F02LogP2 * (q11EdgeS005G031082F02LogY ^ 2)) = N3.frac (2879878731369715449219424798920097459905094213987302455401252221921) (887107212351656625728447431268084656192464746611985844968905458744390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (887107212351656625728447431268084656192464746611985844968905458744390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (887107212351656625728447431268084656192464746611985844968905458744390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2879878731369715449219424798920097459905094213987302455401252221921 : Int) * 887107212351656625728447431268084656192464746611985844968905458744390625 = (2879878731369715449219424798920097459905094213987302455401252221921 : Int) * 887107212351656625728447431268084656192464746611985844968905458744390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F02LogP2 * (q11EdgeS005G031082F02LogY ^ 2)) = q11EdgeS005G031082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F02LogY ^ 2) 2 q11EdgeS005G031082F02LogP2 q11EdgeS005G031082F02LogP3 q11EdgeS005G031082F02LogP2_exact hBridge19
theorem q11EdgeS005G031082F02LogP4_exact : (q11EdgeS005G031082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G031082F02LogP4 := by
  have hBridge1 : q11EdgeS005G031082F02LogP4 = N3.frac (40973110406114886411428591057706474081412837226275495710354836525966791947649036429189761) (852383066773223877507296208569543888267796913933928142802203915241178392646757004269536062890625) := by simp only [q11EdgeS005G031082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F02LogP3 = N3.frac (2879878731369715449219424798920097459905094213987302455401252221921) (887107212351656625728447431268084656192464746611985844968905458744390625) := by simp only [q11EdgeS005G031082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F02LogY = N3.frac (-119278554321) (980233073455) := by simp only [q11EdgeS005G031082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-119278554321 : Int) * (-119278554321 : Int) * (960856878295035425637025 : Int) = (14227373520907747771041 : Int) * 980233073455 * 980233073455 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) = N3.frac (14227373520907747771041) (960856878295035425637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F02LogY ^ 2) = (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) := pow_two q11EdgeS005G031082F02LogY
  have hBridge10 : (q11EdgeS005G031082F02LogY ^ 2) = N3.frac (14227373520907747771041) (960856878295035425637025) := hBridge9.trans hBridge8
  have hInt11 : (887107212351656625728447431268084656192464746611985844968905458744390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (852383066773223877507296208569543888267796913933928142802203915241178392646757004269536062890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2879878731369715449219424798920097459905094213987302455401252221921 : Int) * (14227373520907747771041 : Int) * (852383066773223877507296208569543888267796913933928142802203915241178392646757004269536062890625 : Int) = (40973110406114886411428591057706474081412837226275495710354836525966791947649036429189761 : Int) * 887107212351656625728447431268084656192464746611985844968905458744390625 * 960856878295035425637025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F02LogP3 * (q11EdgeS005G031082F02LogY ^ 2)) = N3.frac (40973110406114886411428591057706474081412837226275495710354836525966791947649036429189761) (852383066773223877507296208569543888267796913933928142802203915241178392646757004269536062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (852383066773223877507296208569543888267796913933928142802203915241178392646757004269536062890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (852383066773223877507296208569543888267796913933928142802203915241178392646757004269536062890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (40973110406114886411428591057706474081412837226275495710354836525966791947649036429189761 : Int) * 852383066773223877507296208569543888267796913933928142802203915241178392646757004269536062890625 = (40973110406114886411428591057706474081412837226275495710354836525966791947649036429189761 : Int) * 852383066773223877507296208569543888267796913933928142802203915241178392646757004269536062890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F02LogP3 * (q11EdgeS005G031082F02LogY ^ 2)) = q11EdgeS005G031082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F02LogY ^ 2) 3 q11EdgeS005G031082F02LogP3 q11EdgeS005G031082F02LogP4 q11EdgeS005G031082F02LogP3_exact hBridge19
theorem q11EdgeS005G031082F02LogP5_exact : (q11EdgeS005G031082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G031082F02LogP5 := by
  have hBridge1 : q11EdgeS005G031082F02LogP5 = N3.frac (582939746061188630651534552221865084079631480994219976854651321182740687954971414454233560685277135377369511201) (819018132651268629847945865619094804430265561055844565309242066147884785638040085628923585099687360481313485853525390625) := by simp only [q11EdgeS005G031082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F02LogP4 = N3.frac (40973110406114886411428591057706474081412837226275495710354836525966791947649036429189761) (852383066773223877507296208569543888267796913933928142802203915241178392646757004269536062890625) := by simp only [q11EdgeS005G031082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F02LogY = N3.frac (-119278554321) (980233073455) := by simp only [q11EdgeS005G031082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-119278554321 : Int) * (-119278554321 : Int) * (960856878295035425637025 : Int) = (14227373520907747771041 : Int) * 980233073455 * 980233073455 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) = N3.frac (14227373520907747771041) (960856878295035425637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F02LogY ^ 2) = (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) := pow_two q11EdgeS005G031082F02LogY
  have hBridge10 : (q11EdgeS005G031082F02LogY ^ 2) = N3.frac (14227373520907747771041) (960856878295035425637025) := hBridge9.trans hBridge8
  have hInt11 : (852383066773223877507296208569543888267796913933928142802203915241178392646757004269536062890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (819018132651268629847945865619094804430265561055844565309242066147884785638040085628923585099687360481313485853525390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (40973110406114886411428591057706474081412837226275495710354836525966791947649036429189761 : Int) * (14227373520907747771041 : Int) * (819018132651268629847945865619094804430265561055844565309242066147884785638040085628923585099687360481313485853525390625 : Int) = (582939746061188630651534552221865084079631480994219976854651321182740687954971414454233560685277135377369511201 : Int) * 852383066773223877507296208569543888267796913933928142802203915241178392646757004269536062890625 * 960856878295035425637025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F02LogP4 * (q11EdgeS005G031082F02LogY ^ 2)) = N3.frac (582939746061188630651534552221865084079631480994219976854651321182740687954971414454233560685277135377369511201) (819018132651268629847945865619094804430265561055844565309242066147884785638040085628923585099687360481313485853525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (819018132651268629847945865619094804430265561055844565309242066147884785638040085628923585099687360481313485853525390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (819018132651268629847945865619094804430265561055844565309242066147884785638040085628923585099687360481313485853525390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (582939746061188630651534552221865084079631480994219976854651321182740687954971414454233560685277135377369511201 : Int) * 819018132651268629847945865619094804430265561055844565309242066147884785638040085628923585099687360481313485853525390625 = (582939746061188630651534552221865084079631480994219976854651321182740687954971414454233560685277135377369511201 : Int) * 819018132651268629847945865619094804430265561055844565309242066147884785638040085628923585099687360481313485853525390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F02LogP4 * (q11EdgeS005G031082F02LogY ^ 2)) = q11EdgeS005G031082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F02LogY ^ 2) 4 q11EdgeS005G031082F02LogP4 q11EdgeS005G031082F02LogP5 q11EdgeS005G031082F02LogP4_exact hBridge19
theorem q11EdgeS005G031082F02LogP6_exact : (q11EdgeS005G031082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G031082F02LogP6 := by
  have hBridge1 : q11EdgeS005G031082F02LogP6 = N3.frac (8293701507395641678594953574319401963612716548232658103578076034422584291674021901693732031234726493947519319060619577706539432930241) (786959206206327201786243322100301763739695774493416343137469905316677935061805662485869540881091263738310427921376441797303043447179902587890625) := by simp only [q11EdgeS005G031082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082F02LogP5 = N3.frac (582939746061188630651534552221865084079631480994219976854651321182740687954971414454233560685277135377369511201) (819018132651268629847945865619094804430265561055844565309242066147884785638040085628923585099687360481313485853525390625) := by simp only [q11EdgeS005G031082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F02LogY = N3.frac (-119278554321) (980233073455) := by simp only [q11EdgeS005G031082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-119278554321 : Int) * (-119278554321 : Int) * (960856878295035425637025 : Int) = (14227373520907747771041 : Int) * 980233073455 * 980233073455 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) = N3.frac (14227373520907747771041) (960856878295035425637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F02LogY ^ 2) = (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) := pow_two q11EdgeS005G031082F02LogY
  have hBridge10 : (q11EdgeS005G031082F02LogY ^ 2) = N3.frac (14227373520907747771041) (960856878295035425637025) := hBridge9.trans hBridge8
  have hInt11 : (819018132651268629847945865619094804430265561055844565309242066147884785638040085628923585099687360481313485853525390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (786959206206327201786243322100301763739695774493416343137469905316677935061805662485869540881091263738310427921376441797303043447179902587890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (582939746061188630651534552221865084079631480994219976854651321182740687954971414454233560685277135377369511201 : Int) * (14227373520907747771041 : Int) * (786959206206327201786243322100301763739695774493416343137469905316677935061805662485869540881091263738310427921376441797303043447179902587890625 : Int) = (8293701507395641678594953574319401963612716548232658103578076034422584291674021901693732031234726493947519319060619577706539432930241 : Int) * 819018132651268629847945865619094804430265561055844565309242066147884785638040085628923585099687360481313485853525390625 * 960856878295035425637025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082F02LogP5 * (q11EdgeS005G031082F02LogY ^ 2)) = N3.frac (8293701507395641678594953574319401963612716548232658103578076034422584291674021901693732031234726493947519319060619577706539432930241) (786959206206327201786243322100301763739695774493416343137469905316677935061805662485869540881091263738310427921376441797303043447179902587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (786959206206327201786243322100301763739695774493416343137469905316677935061805662485869540881091263738310427921376441797303043447179902587890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (786959206206327201786243322100301763739695774493416343137469905316677935061805662485869540881091263738310427921376441797303043447179902587890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8293701507395641678594953574319401963612716548232658103578076034422584291674021901693732031234726493947519319060619577706539432930241 : Int) * 786959206206327201786243322100301763739695774493416343137469905316677935061805662485869540881091263738310427921376441797303043447179902587890625 = (8293701507395641678594953574319401963612716548232658103578076034422584291674021901693732031234726493947519319060619577706539432930241 : Int) * 786959206206327201786243322100301763739695774493416343137469905316677935061805662485869540881091263738310427921376441797303043447179902587890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082F02LogP5 * (q11EdgeS005G031082F02LogY ^ 2)) = q11EdgeS005G031082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F02LogY ^ 2) 5 q11EdgeS005G031082F02LogP5 q11EdgeS005G031082F02LogP6 q11EdgeS005G031082F02LogP5_exact hBridge19
def q11EdgeS005G031082F02LogPositive : QI := ⟨((252181490499 : Rat) / 137438953472), ((63045372625 : Rat) / 34359738368)⟩
theorem q11EdgeS005G031082F02LogPositive_exact : logPos q11EdgeS005G031082F02LogArgument q11EdgeS005G031082F02LogK = q11EdgeS005G031082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G031082F02LogArgument q11EdgeS005G031082F02LogK q11EdgeS005G031082F02LogDown q11EdgeS005G031082F02LogUp q11EdgeS005G031082F02LogY q11EdgeS005G031082F02LogH0 q11EdgeS005G031082F02LogP6 q11EdgeS005G031082F02LogPositive
    q11EdgeS005G031082F02LogDown_exact q11EdgeS005G031082F02LogUp_exact q11EdgeS005G031082F02LogY_exact q11EdgeS005G031082F02LogH0_exact q11EdgeS005G031082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F02LogDown = N3.frac (430477259567) (549755813888) := by simp only [q11EdgeS005G031082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082F02LogUp = N3.frac (860954519135) (1099511627776) := by simp only [q11EdgeS005G031082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082F02LogY = N3.frac (-119278554321) (980233073455) := by simp only [q11EdgeS005G031082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G031082F02LogH0 = N3.frac (63378455216368912882183416054464346844323473609320268205394722342988714266432216238412396577317682936269774545250031752732) (63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125) := by simp only [q11EdgeS005G031082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082F02LogP6 = N3.frac (8293701507395641678594953574319401963612716548232658103578076034422584291674021901693732031234726493947519319060619577706539432930241) (786959206206327201786243322100301763739695774493416343137469905316677935061805662485869540881091263738310427921376441797303043447179902587890625) := by simp only [q11EdgeS005G031082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (430477259567 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G031082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (980233073455 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-119278554321 : Int) * 1 < (0 : Int) * 980233073455 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G031082F02LogY) = N3.frac (119278554321) (980233073455) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-119278554321) (980233073455))
  have hInt18 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61817806926577851129032261838418460169091004807442006432075435372287094729937160474986897969851491362164510827682646035140185888671875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-119278554321 : Int) * (63378455216368912882183416054464346844323473609320268205394722342988714266432216238412396577317682936269774545250031752732 : Int) * (61817806926577851129032261838418460169091004807442006432075435372287094729937160474986897969851491362164510827682646035140185888671875 : Int) = (-7559690513306725183593231264937769089628422377404717543023463574234891748118582771457891331947381720587709084206028984945218702154972 : Int) * 980233073455 * 63064396214147684498291831652670299941130448201300031528811639093387128494129086593427116052675926757061138410721455078125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogH0) = N3.frac (-7559690513306725183593231264937769089628422377404717543023463574234891748118582771457891331947381720587709084206028984945218702154972) (61817806926577851129032261838418460169091004807442006432075435372287094729937160474986897969851491362164510827682646035140185888671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (61817806926577851129032261838418460169091004807442006432075435372287094729937160474986897969851491362164510827682646035140185888671875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61817806926577851129032261838418460169091004807442006432075435372287094729937160474986897969851491362164510827682646035140185888671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-7559690513306725183593231264937769089628422377404717543023463574234891748118582771457891331947381720587709084206028984945218702154972 : Int) * (61817806926577851129032261838418460169091004807442006432075435372287094729937160474986897969851491362164510827682646035140185888671875 : Int) = (-15119381026613450367186462529875538179256844754809435086046927148469783496237165542915782663894763441175418168412057969890437404309944 : Int) * 1 * 61817806926577851129032261838418460169091004807442006432075435372287094729937160474986897969851491362164510827682646035140185888671875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogH0)) = N3.frac (-15119381026613450367186462529875538179256844754809435086046927148469783496237165542915782663894763441175418168412057969890437404309944) (61817806926577851129032261838418460169091004807442006432075435372287094729937160474986897969851491362164510827682646035140185888671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (786959206206327201786243322100301763739695774493416343137469905316677935061805662485869540881091263738310427921376441797303043447179902587890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (771403441383335223874299257560848323653519263618358097696569022861135057356016669920446295566041858148554023590247076637002286408254553866035535609130859375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (119278554321 : Int) * (8293701507395641678594953574319401963612716548232658103578076034422584291674021901693732031234726493947519319060619577706539432930241 : Int) * (771403441383335223874299257560848323653519263618358097696569022861135057356016669920446295566041858148554023590247076637002286408254553866035535609130859375 : Int) = (989260725772050629198939792870929897721013476204744726153858386736542486303641129425719537992848992809897060821769042991385544347698287322121361 : Int) * 980233073455 * 786959206206327201786243322100301763739695774493416343137469905316677935061805662485869540881091263738310427921376441797303043447179902587890625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G031082F02LogY) * q11EdgeS005G031082F02LogP6) = N3.frac (989260725772050629198939792870929897721013476204744726153858386736542486303641129425719537992848992809897060821769042991385544347698287322121361) (771403441383335223874299257560848323653519263618358097696569022861135057356016669920446295566041858148554023590247076637002286408254553866035535609130859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (980233073455 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-119278554321 : Int) * (-119278554321 : Int) * (960856878295035425637025 : Int) = (14227373520907747771041 : Int) * 980233073455 * 980233073455 := by decide +kernel
  have hBridge37 : (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) = N3.frac (14227373520907747771041) (960856878295035425637025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G031082F02LogY ^ 2) = (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogY) := pow_two q11EdgeS005G031082F02LogY
  have hBridge39 : (q11EdgeS005G031082F02LogY ^ 2) = N3.frac (14227373520907747771041) (960856878295035425637025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 960856878295035425637025 - (14227373520907747771041 : Int) * 1) * (960856878295035425637025 : Int) = (946629504774127677865984 : Int) * 1 * 960856878295035425637025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G031082F02LogY ^ 2)) = N3.frac (946629504774127677865984) (960856878295035425637025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (771403441383335223874299257560848323653519263618358097696569022861135057356016669920446295566041858148554023590247076637002286408254553866035535609130859375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (960856878295035425637025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (759981298144532869590923418075004688850193248989959228854693461502618979238806244381884616477751300382263378518359805718185799366980743707020492800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (946629504774127677865984 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (989260725772050629198939792870929897721013476204744726153858386736542486303641129425719537992848992809897060821769042991385544347698287322121361 : Int) * 960856878295035425637025 * (759981298144532869590923418075004688850193248989959228854693461502618979238806244381884616477751300382263378518359805718185799366980743707020492800000000000 : Int) = (989260725772050629198939792870929897721013476204744726153858386736542486303641129425719537992848992809897060821769042991385544347698287322121361 : Int) * 771403441383335223874299257560848323653519263618358097696569022861135057356016669920446295566041858148554023590247076637002286408254553866035535609130859375 * (946629504774127677865984 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G031082F02LogY) * q11EdgeS005G031082F02LogP6) / ((1 : Rat) - (q11EdgeS005G031082F02LogY ^ 2))) = N3.frac (989260725772050629198939792870929897721013476204744726153858386736542486303641129425719537992848992809897060821769042991385544347698287322121361) (759981298144532869590923418075004688850193248989959228854693461502618979238806244381884616477751300382263378518359805718185799366980743707020492800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (759981298144532869590923418075004688850193248989959228854693461502618979238806244381884616477751300382263378518359805718185799366980743707020492800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (379990649072266434795461709037502344425096624494979614427346730751309489619403122190942308238875650191131689259179902859092899683490371853510246400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (989260725772050629198939792870929897721013476204744726153858386736542486303641129425719537992848992809897060821769042991385544347698287322121361 : Int) * (379990649072266434795461709037502344425096624494979614427346730751309489619403122190942308238875650191131689259179902859092899683490371853510246400000000000 : Int) = (989260725772050629198939792870929897721013476204744726153858386736542486303641129425719537992848992809897060821769042991385544347698287322121361 : Int) * 1 * 759981298144532869590923418075004688850193248989959228854693461502618979238806244381884616477751300382263378518359805718185799366980743707020492800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G031082F02LogY) * q11EdgeS005G031082F02LogP6) / ((1 : Rat) - (q11EdgeS005G031082F02LogY ^ 2)))) = N3.frac (989260725772050629198939792870929897721013476204744726153858386736542486303641129425719537992848992809897060821769042991385544347698287322121361) (379990649072266434795461709037502344425096624494979614427346730751309489619403122190942308238875650191131689259179902859092899683490371853510246400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G031082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G031082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G031082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G031082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((860954519135 : Int) * 549755813888 - (430477259567 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G031082F02LogUp - q11EdgeS005G031082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (860954519134 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (430477259567 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (860954519134 : Int) = (1 : Int) * 1099511627776 * (430477259567 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082F02LogUp - q11EdgeS005G031082F02LogDown) / q11EdgeS005G031082F02LogDown) = N3.frac (1) (860954519134) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (61817806926577851129032261838418460169091004807442006432075435372287094729937160474986897969851491362164510827682646035140185888671875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (379990649072266434795461709037502344425096624494979614427346730751309489619403122190942308238875650191131689259179902859092899683490371853510246400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (5851855995712903095850110319177536104146488017222686062181139653570166140138808081740511546878685012943428014591370504030030655125751726544057794560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-15119381026613450367186462529875538179256844754809435086046927148469783496237165542915782663894763441175418168412057969890437404309944 : Int) * 379990649072266434795461709037502344425096624494979614427346730751309489619403122190942308238875650191131689259179902859092899683490371853510246400000000000 - (989260725772050629198939792870929897721013476204744726153858386736542486303641129425719537992848992809897060821769042991385544347698287322121361 : Int) * 61817806926577851129032261838418460169091004807442006432075435372287094729937160474986897969851491362164510827682646035140185888671875) * (5851855995712903095850110319177536104146488017222686062181139653570166140138808081740511546878685012943428014591370504030030655125751726544057794560000000000 : Int) = (-1431245217386677879749052226572297808334278828040394209637615266410047636157621118952249098483334363912222415224111449108245866918041098612728881810163723449 : Int) * 61817806926577851129032261838418460169091004807442006432075435372287094729937160474986897969851491362164510827682646035140185888671875 * 379990649072266434795461709037502344425096624494979614427346730751309489619403122190942308238875650191131689259179902859092899683490371853510246400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082F02LogY) * q11EdgeS005G031082F02LogP6) / ((1 : Rat) - (q11EdgeS005G031082F02LogY ^ 2))))) = N3.frac (-1431245217386677879749052226572297808334278828040394209637615266410047636157621118952249098483334363912222415224111449108245866918041098612728881810163723449) (5851855995712903095850110319177536104146488017222686062181139653570166140138808081740511546878685012943428014591370504030030655125751726544057794560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G031082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5851855995712903095850110319177536104146488017222686062181139653570166140138808081740511546878685012943428014591370504030030655125751726544057794560000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (285735156040669096477056167928590630085277735215951467879938459646980768561465238366235915374935791647628321024969262892091340582312096022659072000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1431245217386677879749052226572297808334278828040394209637615266410047636157621118952249098483334363912222415224111449108245866918041098612728881810163723449 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 5851855995712903095850110319177536104146488017222686062181139653570166140138808081740511546878685012943428014591370504030030655125751726544057794560000000000) * (285735156040669096477056167928590630085277735215951467879938459646980768561465238366235915374935791647628321024969262892091340582312096022659072000000000000000000000 : Int) = (524284533009128548843058263340991752707717033616243971041688908691629871875419061351906764498299486847671836363328898981622564839619592149553629836522926783393039947 : Int) * 5851855995712903095850110319177536104146488017222686062181139653570166140138808081740511546878685012943428014591370504030030655125751726544057794560000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082F02LogY) * q11EdgeS005G031082F02LogP6) / ((1 : Rat) - (q11EdgeS005G031082F02LogY ^ 2))))) + ((q11EdgeS005G031082F02LogK : Rat) * L2.lo)) = N3.frac (524284533009128548843058263340991752707717033616243971041688908691629871875419061351906764498299486847671836363328898981622564839619592149553629836522926783393039947) (285735156040669096477056167928590630085277735215951467879938459646980768561465238366235915374935791647628321024969262892091340582312096022659072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (61817806926577851129032261838418460169091004807442006432075435372287094729937160474986897969851491362164510827682646035140185888671875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (379990649072266434795461709037502344425096624494979614427346730751309489619403122190942308238875650191131689259179902859092899683490371853510246400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (29259279978564515479250551595887680520732440086113430310905698267850830700694040408702557734393425064717140072956852520150153275628758632720288972800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-15119381026613450367186462529875538179256844754809435086046927148469783496237165542915782663894763441175418168412057969890437404309944 : Int) * 379990649072266434795461709037502344425096624494979614427346730751309489619403122190942308238875650191131689259179902859092899683490371853510246400000000000 + (989260725772050629198939792870929897721013476204744726153858386736542486303641129425719537992848992809897060821769042991385544347698287322121361 : Int) * 61817806926577851129032261838418460169091004807442006432075435372287094729937160474986897969851491362164510827682646035140185888671875) * (29259279978564515479250551595887680520732440086113430310905698267850830700694040408702557734393425064717140072956852520150153275628758632720288972800000000000 : Int) = (-7156226086781043246976365335964852313569270935952934972852545644222543989230678051870484758485111010710213331227833098174676901969532119234098872803211927651 : Int) * 61817806926577851129032261838418460169091004807442006432075435372287094729937160474986897969851491362164510827682646035140185888671875 * 379990649072266434795461709037502344425096624494979614427346730751309489619403122190942308238875650191131689259179902859092899683490371853510246400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082F02LogY) * q11EdgeS005G031082F02LogP6) / ((1 : Rat) - (q11EdgeS005G031082F02LogY ^ 2))))) = N3.frac (-7156226086781043246976365335964852313569270935952934972852545644222543989230678051870484758485111010710213331227833098174676901969532119234098872803211927651) (29259279978564515479250551595887680520732440086113430310905698267850830700694040408702557734393425064717140072956852520150153275628758632720288972800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (29259279978564515479250551595887680520732440086113430310905698267850830700694040408702557734393425064717140072956852520150153275628758632720288972800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (860954519134 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (29259279978564515479250551595887680520732440086113430310905698267850830700694040408702557734393425064717140072956852520150153275628758632720288972800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-7156226086781043246976365335964852313569270935952934972852545644222543989230678051870484758485111010710213331227833098174676901969532119234098872803211927651 : Int) * 860954519134 + (1 : Int) * 29259279978564515479250551595887680520732440086113430310905698267850830700694040408702557734393425064717140072956852520150153275628758632720288972800000000000) * (29259279978564515479250551595887680520732440086113430310905698267850830700694040408702557734393425064717140072956852520150153275628758632720288972800000000000 : Int) = (-7156226086747058548216673285558817082756481672235952637403490643257118627268574415827229199269088923950661209707535745755254840377510210092696453603211927651 : Int) * 29259279978564515479250551595887680520732440086113430310905698267850830700694040408702557734393425064717140072956852520150153275628758632720288972800000000000 * 860954519134 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082F02LogY) * q11EdgeS005G031082F02LogP6) / ((1 : Rat) - (q11EdgeS005G031082F02LogY ^ 2))))) + ((q11EdgeS005G031082F02LogUp - q11EdgeS005G031082F02LogDown) / q11EdgeS005G031082F02LogDown)) = N3.frac (-7156226086747058548216673285558817082756481672235952637403490643257118627268574415827229199269088923950661209707535745755254840377510210092696453603211927651) (29259279978564515479250551595887680520732440086113430310905698267850830700694040408702557734393425064717140072956852520150153275628758632720288972800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G031082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (29259279978564515479250551595887680520732440086113430310905698267850830700694040408702557734393425064717140072956852520150153275628758632720288972800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (285735156040669096477056167928590630085277735215951467879938459646980768561465238366235915374935791647628321024969262892091340582312096022659072000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-7156226086747058548216673285558817082756481672235952637403490643257118627268574415827229199269088923950661209707535745755254840377510210092696453603211927651 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 29259279978564515479250551595887680520732440086113430310905698267850830700694040408702557734393425064717140072956852520150153275628758632720288972800000000000) * (285735156040669096477056167928590630085277735215951467879938459646980768561465238366235915374935791647628321024969262892091340582312096022659072000000000000000000000 : Int) = (524284533010948186056108709505428915845926644190010391474762961514398034418898048400125209666753246777716353351768369440412856972740352310993067485687897149527423413 : Int) * 29259279978564515479250551595887680520732440086113430310905698267850830700694040408702557734393425064717140072956852520150153275628758632720288972800000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082F02LogY) * q11EdgeS005G031082F02LogP6) / ((1 : Rat) - (q11EdgeS005G031082F02LogY ^ 2))))) + ((q11EdgeS005G031082F02LogUp - q11EdgeS005G031082F02LogDown) / q11EdgeS005G031082F02LogDown)) + ((q11EdgeS005G031082F02LogK : Rat) * L2.hi)) = N3.frac (524284533010948186056108709505428915845926644190010391474762961514398034418898048400125209666753246777716353351768369440412856972740352310993067485687897149527423413) (285735156040669096477056167928590630085277735215951467879938459646980768561465238366235915374935791647628321024969262892091340582312096022659072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (285735156040669096477056167928590630085277735215951467879938459646980768561465238366235915374935791647628321024969262892091340582312096022659072000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2017451923992 : Int) * 285735156040669096477056167928590630085277735215951467879938459646980768561465238366235915374935791647628321024969262892091340582312096022659072000000000000000000000 ≤ (524284533009128548843058263340991752707717033616243971041688908691629871875419061351906764498299486847671836363328898981622564839619592149553629836522926783393039947 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (524284533009128548843058263340991752707717033616243971041688908691629871875419061351906764498299486847671836363328898981622564839619592149553629836522926783393039947 : Int) * 1099511627776 < ((2017451923992 : Int)+1) * 285735156040669096477056167928590630085277735215951467879938459646980768561465238366235915374935791647628321024969262892091340582312096022659072000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082F02LogY) * q11EdgeS005G031082F02LogP6) / ((1 : Rat) - (q11EdgeS005G031082F02LogY ^ 2))))) + ((q11EdgeS005G031082F02LogK : Rat) * L2.lo))) = N3.frac (2017451923992) 1099511627776 := root129_rdn_cert (2017451923992 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (285735156040669096477056167928590630085277735215951467879938459646980768561465238366235915374935791647628321024969262892091340582312096022659072000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2017451924000 : Int)-1) * 285735156040669096477056167928590630085277735215951467879938459646980768561465238366235915374935791647628321024969262892091340582312096022659072000000000000000000000 < (524284533010948186056108709505428915845926644190010391474762961514398034418898048400125209666753246777716353351768369440412856972740352310993067485687897149527423413 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (524284533010948186056108709505428915845926644190010391474762961514398034418898048400125209666753246777716353351768369440412856972740352310993067485687897149527423413 : Int) * 1099511627776 ≤ (2017451924000 : Int) * 285735156040669096477056167928590630085277735215951467879938459646980768561465238366235915374935791647628321024969262892091340582312096022659072000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082F02LogY) * q11EdgeS005G031082F02LogP6) / ((1 : Rat) - (q11EdgeS005G031082F02LogY ^ 2))))) + ((q11EdgeS005G031082F02LogUp - q11EdgeS005G031082F02LogDown) / q11EdgeS005G031082F02LogDown)) + ((q11EdgeS005G031082F02LogK : Rat) * L2.hi))) = N3.frac (2017451924000) 1099511627776 := root129_rup_cert (2017451924000 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G031082F02LogPositive.lo = N3.frac (252181490499) (137438953472) := by simp only [q11EdgeS005G031082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G031082F02LogPositive.hi = N3.frac (63045372625) (34359738368) := by simp only [q11EdgeS005G031082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2017451923992 : Int) * 137438953472 = (252181490499 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082F02LogY) * q11EdgeS005G031082F02LogP6) / ((1 : Rat) - (q11EdgeS005G031082F02LogY ^ 2))))) + ((q11EdgeS005G031082F02LogK : Rat) * L2.lo))) = q11EdgeS005G031082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2017451924000 : Int) * 34359738368 = (63045372625 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G031082F02LogY * q11EdgeS005G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082F02LogY) * q11EdgeS005G031082F02LogP6) / ((1 : Rat) - (q11EdgeS005G031082F02LogY ^ 2))))) + ((q11EdgeS005G031082F02LogUp - q11EdgeS005G031082F02LogDown) / q11EdgeS005G031082F02LogDown)) + ((q11EdgeS005G031082F02LogK : Rat) * L2.hi))) = q11EdgeS005G031082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G031082F02LogValue : QI := ⟨((252181490499 : Rat) / 137438953472), ((63045372625 : Rat) / 34359738368)⟩
theorem q11EdgeS005G031082F02LogValue_exact : logI q11EdgeS005G031082F02LogArgument = q11EdgeS005G031082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G031082F02LogArgument q11EdgeS005G031082F02LogK q11EdgeS005G031082F02LogPositive q11EdgeS005G031082F02LogValue q11EdgeS005G031082F02LogK_exact q11EdgeS005G031082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F02LogArgument = N3.frac (1298717315070938974824114160810583745911321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (207321460858047141582429878684808025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 207321460858047141582429878684808025000000 < (1298717315070938974824114160810583745911321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G031082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082F02LogPositive.lo = N3.frac (252181490499) (137438953472) := by simp only [q11EdgeS005G031082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G031082F02LogPositive.hi = N3.frac (63045372625) (34359738368) := by simp only [q11EdgeS005G031082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G031082F02LogValue.lo = N3.frac (252181490499) (137438953472) := by simp only [q11EdgeS005G031082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G031082F02LogValue.hi = N3.frac (63045372625) (34359738368) := by simp only [q11EdgeS005G031082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (252181490499 : Int) * 137438953472 = (252181490499 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082F02LogPositive.lo = q11EdgeS005G031082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (63045372625 : Int) * 34359738368 = (63045372625 : Int) * 34359738368 := by decide +kernel
  have hBridge20 : q11EdgeS005G031082F02LogPositive.hi = q11EdgeS005G031082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G031082F02AtanMagnitude : Rat := ((1119857840464792985861 : Rat) / 211271702365625000000)
def q11EdgeS005G031082F02AtanReduced : Rat := ((211271702365625000000 : Rat) / 1119857840464792985861)
def q11EdgeS005G031082F02AtanRatio : Rat := ((-274771031002292985861 : Rat) / 4690703064224796943444)
def q11EdgeS005G031082F02AtanDown : Rat := ((-64406964037 : Rat) / 1099511627776)
def q11EdgeS005G031082F02AtanUp : Rat := ((-16101741009 : Rat) / 274877906944)
def q11EdgeS005G031082F02AtanIndex : Nat := 1
theorem q11EdgeS005G031082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G031082F02AtanArgument = q11EdgeS005G031082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G031082F02AtanArgument = N3.frac (1119857840464792985861) (211271702365625000000) := by simp only [q11EdgeS005G031082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 211271702365625000000 ≤ (1119857840464792985861 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G031082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G031082F02AtanMagnitude = N3.frac (1119857840464792985861) (211271702365625000000) := by simp only [q11EdgeS005G031082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1119857840464792985861 : Int) * 211271702365625000000 = (1119857840464792985861 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G031082F02AtanArgument = q11EdgeS005G031082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G031082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082F02AtanMagnitude = q11EdgeS005G031082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G031082F02AtanMagnitude = N3.frac (1119857840464792985861) (211271702365625000000) := by simp only [q11EdgeS005G031082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 211271702365625000000 < (1119857840464792985861 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G031082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1119857840464792985861 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1119857840464792985861 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 211271702365625000000 * (1119857840464792985861 : Int) = (211271702365625000000 : Int) * 1 * (1119857840464792985861 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G031082F02AtanMagnitude) = N3.frac (211271702365625000000) (1119857840464792985861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G031082F02AtanReduced = N3.frac (211271702365625000000) (1119857840464792985861) := by simp only [q11EdgeS005G031082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1119857840464792985861 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1119857840464792985861 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (211271702365625000000 : Int) * 1119857840464792985861 = (211271702365625000000 : Int) * 1119857840464792985861 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G031082F02AtanMagnitude) = q11EdgeS005G031082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G031082F02AtanIndex_exact : atIdx q11EdgeS005G031082F02AtanReduced = q11EdgeS005G031082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G031082F02AtanReduced = N3.frac (211271702365625000000) (1119857840464792985861) := by simp only [q11EdgeS005G031082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1119857840464792985861 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1119857840464792985861 ≤ (211271702365625000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1119857840464792985861 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (211271702365625000000 : Int) * 8 < (3 : Int) * 1119857840464792985861 := by decide +kernel
  have hBridge25 : q11EdgeS005G031082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G031082F02AtanIndex]
theorem q11EdgeS005G031082F02AtanRatio_exact : (q11EdgeS005G031082F02AtanReduced - (q11EdgeS005G031082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082F02AtanReduced * ((q11EdgeS005G031082F02AtanIndex : Rat) / 4)) = q11EdgeS005G031082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G031082F02AtanReduced = N3.frac (211271702365625000000) (1119857840464792985861) := by simp only [q11EdgeS005G031082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G031082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G031082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G031082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G031082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1119857840464792985861 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4479431361859171943444 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((211271702365625000000 : Int) * 4 - (1 : Int) * 1119857840464792985861) * (4479431361859171943444 : Int) = (-274771031002292985861 : Int) * 1119857840464792985861 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082F02AtanReduced - ((q11EdgeS005G031082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-274771031002292985861) (4479431361859171943444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1119857840464792985861 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1119857840464792985861 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (211271702365625000000 : Int) * (1 : Int) * (1119857840464792985861 : Int) = (52817925591406250000 : Int) * 1119857840464792985861 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082F02AtanReduced * ((q11EdgeS005G031082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (52817925591406250000) (1119857840464792985861) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1119857840464792985861 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1119857840464792985861 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1119857840464792985861 + (52817925591406250000 : Int) * 1) * (1119857840464792985861 : Int) = (1172675766056199235861 : Int) * 1 * 1119857840464792985861 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G031082F02AtanReduced * ((q11EdgeS005G031082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1172675766056199235861) (1119857840464792985861) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4479431361859171943444 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1119857840464792985861 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4690703064224796943444 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1172675766056199235861 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-274771031002292985861 : Int) * 1119857840464792985861 * (4690703064224796943444 : Int) = (-274771031002292985861 : Int) * 4479431361859171943444 * (1172675766056199235861 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G031082F02AtanReduced - ((q11EdgeS005G031082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082F02AtanReduced * ((q11EdgeS005G031082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-274771031002292985861) (4690703064224796943444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G031082F02AtanRatio = N3.frac (-274771031002292985861) (4690703064224796943444) := by simp only [q11EdgeS005G031082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (4690703064224796943444 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (4690703064224796943444 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-274771031002292985861 : Int) * 4690703064224796943444 = (-274771031002292985861 : Int) * 4690703064224796943444 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082F02AtanReduced - ((q11EdgeS005G031082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082F02AtanReduced * ((q11EdgeS005G031082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082F02AtanDown_exact : rdn q11EdgeS005G031082F02AtanRatio = q11EdgeS005G031082F02AtanDown := by
  have hBridge1 : q11EdgeS005G031082F02AtanRatio = N3.frac (-274771031002292985861) (4690703064224796943444) := by simp only [q11EdgeS005G031082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4690703064224796943444 : Nat) := by decide +kernel
  have hInt3 : (-64406964037 : Int) * 4690703064224796943444 ≤ (-274771031002292985861 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-274771031002292985861 : Int) * 1099511627776 < ((-64406964037 : Int)+1) * 4690703064224796943444 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G031082F02AtanRatio) = N3.frac (-64406964037) 1099511627776 := root129_rdn_cert (-64406964037 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082F02AtanDown = N3.frac (-64406964037) (1099511627776) := by simp only [q11EdgeS005G031082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-64406964037 : Int) * 1099511627776 = (-64406964037 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G031082F02AtanRatio) = q11EdgeS005G031082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G031082F02AtanUp_exact : rup q11EdgeS005G031082F02AtanRatio = q11EdgeS005G031082F02AtanUp := by
  have hBridge1 : q11EdgeS005G031082F02AtanRatio = N3.frac (-274771031002292985861) (4690703064224796943444) := by simp only [q11EdgeS005G031082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (4690703064224796943444 : Nat) := by decide +kernel
  have hInt3 : ((-64406964036 : Int)-1) * 4690703064224796943444 < (-274771031002292985861 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-274771031002292985861 : Int) * 1099511627776 ≤ (-64406964036 : Int) * 4690703064224796943444 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G031082F02AtanRatio) = N3.frac (-64406964036) 1099511627776 := root129_rup_cert (-64406964036 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082F02AtanUp = N3.frac (-16101741009) (274877906944) := by simp only [q11EdgeS005G031082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-64406964036 : Int) * 274877906944 = (-16101741009 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G031082F02AtanRatio) = q11EdgeS005G031082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G031082F02AtanH0 : Rat := ((8937282826210648480470116569601354498792148364599307090814672221121966527834258186770290543672262089857426655323440186051613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G031082F02AtanH1 : Rat := ((2461998212732936604350626733882399393196238828607026221091056257472650725336912332931687134910763483 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G031082F02AtanH2 : Rat := ((1221431973864108180685040012176900102486494870887177557514631496153043484013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G031082F02AtanH3 : Rat := ((144303596205997478323087038380396834231701520208079 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G031082F02AtanH4 : Rat := ((13260849702612750219731615 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G031082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082F02AtanP1 : Rat := ((4148257016463411337369 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G031082F02AtanP2 : Rat := ((17208036274637922919284544529410125135842161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G031082F02AtanP3 : Rat := ((71383357215823665713113537980759957357221176278741834625105014409 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G031082F02AtanP4 : Rat := ((296116512429254604546535778430263901835556710391936863305162658067223889013342705149921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G031082F02AtanP5 : Rat := ((1228367400375330366002357528661075070399259460402451672114043627327026866179415273363397488974381134254697849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G031082F02AtanP6 : Rat := ((5095583687401884603875541208273074499450136524125870983780338457530187764875281877282067378562515937529242676678451251276097619281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G031082F02AtanH6_exact : hsum (-q11EdgeS005G031082F02AtanDown ^ 2) 6 0 = q11EdgeS005G031082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G031082F02AtanDown = N3.frac (-64406964037) (1099511627776) := by simp only [q11EdgeS005G031082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64406964037 : Int) * (-64406964037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4148257016463411337369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F02AtanDown ^ 2) = (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) := pow_two q11EdgeS005G031082F02AtanDown
  have hBridge8 : (q11EdgeS005G031082F02AtanDown ^ 2) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F02AtanDown ^ 2)) = N3.frac (-4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G031082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G031082F02AtanH5_exact : hsum (-q11EdgeS005G031082F02AtanDown ^ 2) 5 1 = q11EdgeS005G031082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G031082F02AtanDown = N3.frac (-64406964037) (1099511627776) := by simp only [q11EdgeS005G031082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64406964037 : Int) * (-64406964037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4148257016463411337369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F02AtanDown ^ 2) = (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) := pow_two q11EdgeS005G031082F02AtanDown
  have hBridge8 : (q11EdgeS005G031082F02AtanDown ^ 2) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F02AtanDown ^ 2)) = N3.frac (-4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4148257016463411337369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH6)) = q11EdgeS005G031082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F02AtanDown ^ 2) 5 0 q11EdgeS005G031082F02AtanH6 q11EdgeS005G031082F02AtanH5 q11EdgeS005G031082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_56e9b41d95fb172d : q11EdgeS005G031082F02AtanH4 = N3.frac (13260849702612750219731615) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F02AtanH4_exact : hsum (-q11EdgeS005G031082F02AtanDown ^ 2) 4 2 = q11EdgeS005G031082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G031082F02AtanDown = N3.frac (-64406964037) (1099511627776) := by simp only [q11EdgeS005G031082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64406964037 : Int) * (-64406964037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4148257016463411337369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F02AtanDown ^ 2) = (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) := pow_two q11EdgeS005G031082F02AtanDown
  have hBridge8 : (q11EdgeS005G031082F02AtanDown ^ 2) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F02AtanDown ^ 2)) = N3.frac (-4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F02AtanH4 = N3.frac (13260849702612750219731615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56e9b41d95fb172d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4148257016463411337369 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4148257016463411337369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH5) = N3.frac (-4148257016463411337369) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4148257016463411337369 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13260849702612750219731615 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH5)) = N3.frac (13260849702612750219731615) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13260849702612750219731615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13260849702612750219731615 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH5)) = q11EdgeS005G031082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F02AtanDown ^ 2) 4 1 q11EdgeS005G031082F02AtanH5 q11EdgeS005G031082F02AtanH4 q11EdgeS005G031082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_57014004105e78ef : q11EdgeS005G031082F02AtanH3 = N3.frac (144303596205997478323087038380396834231701520208079) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F02AtanH3_exact : hsum (-q11EdgeS005G031082F02AtanDown ^ 2) 3 3 = q11EdgeS005G031082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G031082F02AtanDown = N3.frac (-64406964037) (1099511627776) := by simp only [q11EdgeS005G031082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64406964037 : Int) * (-64406964037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4148257016463411337369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F02AtanDown ^ 2) = (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) := pow_two q11EdgeS005G031082F02AtanDown
  have hBridge8 : (q11EdgeS005G031082F02AtanDown ^ 2) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F02AtanDown ^ 2)) = N3.frac (-4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F02AtanH3 = N3.frac (144303596205997478323087038380396834231701520208079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_57014004105e78ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F02AtanH4 = N3.frac (13260849702612750219731615) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56e9b41d95fb172d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4148257016463411337369 : Int) * (13260849702612750219731615 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-55009412823130082725394294073597816319400220935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH4) = N3.frac (-55009412823130082725394294073597816319400220935) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-55009412823130082725394294073597816319400220935 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144303596205997478323087038380396834231701520208079 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH4)) = N3.frac (144303596205997478323087038380396834231701520208079) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144303596205997478323087038380396834231701520208079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144303596205997478323087038380396834231701520208079 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH4)) = q11EdgeS005G031082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F02AtanDown ^ 2) 3 2 q11EdgeS005G031082F02AtanH4 q11EdgeS005G031082F02AtanH3 q11EdgeS005G031082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2b0a1513853f2e2a : q11EdgeS005G031082F02AtanH2 = N3.frac (1221431973864108180685040012176900102486494870887177557514631496153043484013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F02AtanH2_exact : hsum (-q11EdgeS005G031082F02AtanDown ^ 2) 2 4 = q11EdgeS005G031082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G031082F02AtanDown = N3.frac (-64406964037) (1099511627776) := by simp only [q11EdgeS005G031082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64406964037 : Int) * (-64406964037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4148257016463411337369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F02AtanDown ^ 2) = (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) := pow_two q11EdgeS005G031082F02AtanDown
  have hBridge8 : (q11EdgeS005G031082F02AtanDown ^ 2) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F02AtanDown ^ 2)) = N3.frac (-4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F02AtanH2 = N3.frac (1221431973864108180685040012176900102486494870887177557514631496153043484013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b0a1513853f2e2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F02AtanH3 = N3.frac (144303596205997478323087038380396834231701520208079) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_57014004105e78ef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4148257016463411337369 : Int) * (144303596205997478323087038380396834231701520208079 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-598608405462431943237031167588485796390293929525276092728320268548404151 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH3) = N3.frac (-598608405462431943237031167588485796390293929525276092728320268548404151) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-598608405462431943237031167588485796390293929525276092728320268548404151 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221431973864108180685040012176900102486494870887177557514631496153043484013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH3)) = N3.frac (1221431973864108180685040012176900102486494870887177557514631496153043484013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221431973864108180685040012176900102486494870887177557514631496153043484013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221431973864108180685040012176900102486494870887177557514631496153043484013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH3)) = q11EdgeS005G031082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F02AtanDown ^ 2) 2 3 q11EdgeS005G031082F02AtanH3 q11EdgeS005G031082F02AtanH2 q11EdgeS005G031082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4a448eeab0b70ba0 : q11EdgeS005G031082F02AtanH1 = N3.frac (2461998212732936604350626733882399393196238828607026221091056257472650725336912332931687134910763483) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F02AtanH1_exact : hsum (-q11EdgeS005G031082F02AtanDown ^ 2) 1 5 = q11EdgeS005G031082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G031082F02AtanDown = N3.frac (-64406964037) (1099511627776) := by simp only [q11EdgeS005G031082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64406964037 : Int) * (-64406964037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4148257016463411337369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F02AtanDown ^ 2) = (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) := pow_two q11EdgeS005G031082F02AtanDown
  have hBridge8 : (q11EdgeS005G031082F02AtanDown ^ 2) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F02AtanDown ^ 2)) = N3.frac (-4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F02AtanH1 = N3.frac (2461998212732936604350626733882399393196238828607026221091056257472650725336912332931687134910763483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a448eeab0b70ba0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F02AtanH2 = N3.frac (1221431973864108180685040012176900102486494870887177557514631496153043484013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2b0a1513853f2e2a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4148257016463411337369 : Int) * (1221431973864108180685040012176900102486494870887177557514631496153043484013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5066813755714540815623336743433299169884894714907728197776799562013057939727502344834075500981797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH2) = N3.frac (-5066813755714540815623336743433299169884894714907728197776799562013057939727502344834075500981797) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5066813755714540815623336743433299169884894714907728197776799562013057939727502344834075500981797 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461998212732936604350626733882399393196238828607026221091056257472650725336912332931687134910763483 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH2)) = N3.frac (2461998212732936604350626733882399393196238828607026221091056257472650725336912332931687134910763483) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461998212732936604350626733882399393196238828607026221091056257472650725336912332931687134910763483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461998212732936604350626733882399393196238828607026221091056257472650725336912332931687134910763483 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH2)) = q11EdgeS005G031082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F02AtanDown ^ 2) 1 4 q11EdgeS005G031082F02AtanH2 q11EdgeS005G031082F02AtanH1 q11EdgeS005G031082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3cce7ae0fff61b2d : q11EdgeS005G031082F02AtanH0 = N3.frac (8937282826210648480470116569601354498792148364599307090814672221121966527834258186770290543672262089857426655323440186051613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F02AtanH0_exact : hsum (-q11EdgeS005G031082F02AtanDown ^ 2) 0 6 = q11EdgeS005G031082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G031082F02AtanDown = N3.frac (-64406964037) (1099511627776) := by simp only [q11EdgeS005G031082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64406964037 : Int) * (-64406964037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4148257016463411337369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082F02AtanDown ^ 2) = (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) := pow_two q11EdgeS005G031082F02AtanDown
  have hBridge8 : (q11EdgeS005G031082F02AtanDown ^ 2) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082F02AtanDown ^ 2)) = N3.frac (-4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082F02AtanH0 = N3.frac (8937282826210648480470116569601354498792148364599307090814672221121966527834258186770290543672262089857426655323440186051613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3cce7ae0fff61b2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082F02AtanH1 = N3.frac (2461998212732936604350626733882399393196238828607026221091056257472650725336912332931687134910763483) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a448eeab0b70ba0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4148257016463411337369 : Int) * (2461998212732936604350626733882399393196238828607026221091056257472650725336912332931687134910763483 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-10213001360489782687643361389081645760282207553952381143562449291377482454096552621430605443415496067977835562129878496227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH1) = N3.frac (-10213001360489782687643361389081645760282207553952381143562449291377482454096552621430605443415496067977835562129878496227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-10213001360489782687643361389081645760282207553952381143562449291377482454096552621430605443415496067977835562129878496227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8937282826210648480470116569601354498792148364599307090814672221121966527834258186770290543672262089857426655323440186051613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH1)) = N3.frac (8937282826210648480470116569601354498792148364599307090814672221121966527834258186770290543672262089857426655323440186051613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8937282826210648480470116569601354498792148364599307090814672221121966527834258186770290543672262089857426655323440186051613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8937282826210648480470116569601354498792148364599307090814672221121966527834258186770290543672262089857426655323440186051613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082F02AtanDown ^ 2)) * q11EdgeS005G031082F02AtanH1)) = q11EdgeS005G031082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082F02AtanDown ^ 2) 0 5 q11EdgeS005G031082F02AtanH1 q11EdgeS005G031082F02AtanH0 q11EdgeS005G031082F02AtanH1_exact hBridge33
theorem q11EdgeS005G031082F02AtanP0_exact : (q11EdgeS005G031082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G031082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_29a0ed71124dd5b3 : q11EdgeS005G031082F02AtanP1 = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F02AtanP1_exact : (q11EdgeS005G031082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G031082F02AtanP1 = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_29a0ed71124dd5b3
  have hBridge2 : q11EdgeS005G031082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082F02AtanDown = N3.frac (-64406964037) (1099511627776) := by simp only [q11EdgeS005G031082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64406964037 : Int) * (-64406964037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4148257016463411337369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F02AtanDown ^ 2) = (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) := pow_two q11EdgeS005G031082F02AtanDown
  have hBridge10 : (q11EdgeS005G031082F02AtanDown ^ 2) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4148257016463411337369 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4148257016463411337369 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F02AtanP0 * (q11EdgeS005G031082F02AtanDown ^ 2)) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4148257016463411337369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4148257016463411337369 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F02AtanP0 * (q11EdgeS005G031082F02AtanDown ^ 2)) = q11EdgeS005G031082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F02AtanDown ^ 2) 0 q11EdgeS005G031082F02AtanP0 q11EdgeS005G031082F02AtanP1 q11EdgeS005G031082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0fd280e810ea98f9 : q11EdgeS005G031082F02AtanP2 = N3.frac (17208036274637922919284544529410125135842161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F02AtanP2_exact : (q11EdgeS005G031082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G031082F02AtanP2 = N3.frac (17208036274637922919284544529410125135842161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0fd280e810ea98f9
  have hBridge2 : q11EdgeS005G031082F02AtanP1 = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_29a0ed71124dd5b3
  have hBridge3 : q11EdgeS005G031082F02AtanDown = N3.frac (-64406964037) (1099511627776) := by simp only [q11EdgeS005G031082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64406964037 : Int) * (-64406964037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4148257016463411337369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F02AtanDown ^ 2) = (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) := pow_two q11EdgeS005G031082F02AtanDown
  have hBridge10 : (q11EdgeS005G031082F02AtanDown ^ 2) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4148257016463411337369 : Int) * (4148257016463411337369 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (17208036274637922919284544529410125135842161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F02AtanP1 * (q11EdgeS005G031082F02AtanDown ^ 2)) = N3.frac (17208036274637922919284544529410125135842161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17208036274637922919284544529410125135842161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (17208036274637922919284544529410125135842161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F02AtanP1 * (q11EdgeS005G031082F02AtanDown ^ 2)) = q11EdgeS005G031082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F02AtanDown ^ 2) 1 q11EdgeS005G031082F02AtanP1 q11EdgeS005G031082F02AtanP2 q11EdgeS005G031082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_70517c99b7b6e213 : q11EdgeS005G031082F02AtanP3 = N3.frac (71383357215823665713113537980759957357221176278741834625105014409) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F02AtanP3_exact : (q11EdgeS005G031082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G031082F02AtanP3 = N3.frac (71383357215823665713113537980759957357221176278741834625105014409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_70517c99b7b6e213
  have hBridge2 : q11EdgeS005G031082F02AtanP2 = N3.frac (17208036274637922919284544529410125135842161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0fd280e810ea98f9
  have hBridge3 : q11EdgeS005G031082F02AtanDown = N3.frac (-64406964037) (1099511627776) := by simp only [q11EdgeS005G031082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64406964037 : Int) * (-64406964037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4148257016463411337369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F02AtanDown ^ 2) = (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) := pow_two q11EdgeS005G031082F02AtanDown
  have hBridge10 : (q11EdgeS005G031082F02AtanDown ^ 2) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17208036274637922919284544529410125135842161 : Int) * (4148257016463411337369 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (71383357215823665713113537980759957357221176278741834625105014409 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F02AtanP2 * (q11EdgeS005G031082F02AtanDown ^ 2)) = N3.frac (71383357215823665713113537980759957357221176278741834625105014409) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71383357215823665713113537980759957357221176278741834625105014409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (71383357215823665713113537980759957357221176278741834625105014409 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F02AtanP2 * (q11EdgeS005G031082F02AtanDown ^ 2)) = q11EdgeS005G031082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F02AtanDown ^ 2) 2 q11EdgeS005G031082F02AtanP2 q11EdgeS005G031082F02AtanP3 q11EdgeS005G031082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_11ef2b1cdfb39648 : q11EdgeS005G031082F02AtanP4 = N3.frac (296116512429254604546535778430263901835556710391936863305162658067223889013342705149921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F02AtanP4_exact : (q11EdgeS005G031082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G031082F02AtanP4 = N3.frac (296116512429254604546535778430263901835556710391936863305162658067223889013342705149921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11ef2b1cdfb39648
  have hBridge2 : q11EdgeS005G031082F02AtanP3 = N3.frac (71383357215823665713113537980759957357221176278741834625105014409) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_70517c99b7b6e213
  have hBridge3 : q11EdgeS005G031082F02AtanDown = N3.frac (-64406964037) (1099511627776) := by simp only [q11EdgeS005G031082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64406964037 : Int) * (-64406964037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4148257016463411337369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F02AtanDown ^ 2) = (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) := pow_two q11EdgeS005G031082F02AtanDown
  have hBridge10 : (q11EdgeS005G031082F02AtanDown ^ 2) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71383357215823665713113537980759957357221176278741834625105014409 : Int) * (4148257016463411337369 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (296116512429254604546535778430263901835556710391936863305162658067223889013342705149921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F02AtanP3 * (q11EdgeS005G031082F02AtanDown ^ 2)) = N3.frac (296116512429254604546535778430263901835556710391936863305162658067223889013342705149921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (296116512429254604546535778430263901835556710391936863305162658067223889013342705149921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (296116512429254604546535778430263901835556710391936863305162658067223889013342705149921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F02AtanP3 * (q11EdgeS005G031082F02AtanDown ^ 2)) = q11EdgeS005G031082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F02AtanDown ^ 2) 3 q11EdgeS005G031082F02AtanP3 q11EdgeS005G031082F02AtanP4 q11EdgeS005G031082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_02e0f86c101985ca : q11EdgeS005G031082F02AtanP5 = N3.frac (1228367400375330366002357528661075070399259460402451672114043627327026866179415273363397488974381134254697849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F02AtanP5_exact : (q11EdgeS005G031082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G031082F02AtanP5 = N3.frac (1228367400375330366002357528661075070399259460402451672114043627327026866179415273363397488974381134254697849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_02e0f86c101985ca
  have hBridge2 : q11EdgeS005G031082F02AtanP4 = N3.frac (296116512429254604546535778430263901835556710391936863305162658067223889013342705149921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_11ef2b1cdfb39648
  have hBridge3 : q11EdgeS005G031082F02AtanDown = N3.frac (-64406964037) (1099511627776) := by simp only [q11EdgeS005G031082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64406964037 : Int) * (-64406964037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4148257016463411337369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F02AtanDown ^ 2) = (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) := pow_two q11EdgeS005G031082F02AtanDown
  have hBridge10 : (q11EdgeS005G031082F02AtanDown ^ 2) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (296116512429254604546535778430263901835556710391936863305162658067223889013342705149921 : Int) * (4148257016463411337369 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1228367400375330366002357528661075070399259460402451672114043627327026866179415273363397488974381134254697849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F02AtanP4 * (q11EdgeS005G031082F02AtanDown ^ 2)) = N3.frac (1228367400375330366002357528661075070399259460402451672114043627327026866179415273363397488974381134254697849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1228367400375330366002357528661075070399259460402451672114043627327026866179415273363397488974381134254697849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1228367400375330366002357528661075070399259460402451672114043627327026866179415273363397488974381134254697849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F02AtanP4 * (q11EdgeS005G031082F02AtanDown ^ 2)) = q11EdgeS005G031082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F02AtanDown ^ 2) 4 q11EdgeS005G031082F02AtanP4 q11EdgeS005G031082F02AtanP5 q11EdgeS005G031082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fe0650925ec484b4 : q11EdgeS005G031082F02AtanP6 = N3.frac (5095583687401884603875541208273074499450136524125870983780338457530187764875281877282067378562515937529242676678451251276097619281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F02AtanP6_exact : (q11EdgeS005G031082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G031082F02AtanP6 = N3.frac (5095583687401884603875541208273074499450136524125870983780338457530187764875281877282067378562515937529242676678451251276097619281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fe0650925ec484b4
  have hBridge2 : q11EdgeS005G031082F02AtanP5 = N3.frac (1228367400375330366002357528661075070399259460402451672114043627327026866179415273363397488974381134254697849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_02e0f86c101985ca
  have hBridge3 : q11EdgeS005G031082F02AtanDown = N3.frac (-64406964037) (1099511627776) := by simp only [q11EdgeS005G031082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64406964037 : Int) * (-64406964037 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4148257016463411337369 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082F02AtanDown ^ 2) = (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanDown) := pow_two q11EdgeS005G031082F02AtanDown
  have hBridge10 : (q11EdgeS005G031082F02AtanDown ^ 2) = N3.frac (4148257016463411337369) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1228367400375330366002357528661075070399259460402451672114043627327026866179415273363397488974381134254697849 : Int) * (4148257016463411337369 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5095583687401884603875541208273074499450136524125870983780338457530187764875281877282067378562515937529242676678451251276097619281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082F02AtanP5 * (q11EdgeS005G031082F02AtanDown ^ 2)) = N3.frac (5095583687401884603875541208273074499450136524125870983780338457530187764875281877282067378562515937529242676678451251276097619281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5095583687401884603875541208273074499450136524125870983780338457530187764875281877282067378562515937529242676678451251276097619281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5095583687401884603875541208273074499450136524125870983780338457530187764875281877282067378562515937529242676678451251276097619281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082F02AtanP5 * (q11EdgeS005G031082F02AtanDown ^ 2)) = q11EdgeS005G031082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082F02AtanDown ^ 2) 5 q11EdgeS005G031082F02AtanP5 q11EdgeS005G031082F02AtanP6 q11EdgeS005G031082F02AtanP5_exact hBridge19
def q11EdgeS005G031082F02AtanSeries : QI := ⟨((-695885813618903965007947846738140626556211691802858103564584392661443164261264648202650159295868847897930744542384522044361942554592617726480713724854132843441 : Rat) / (3465 * 2 ^ 520)), ((-695885813608086931330014330350401136808570998528272087981668319014637237431582693672597622632516356005919635194490860138108347926631083428053581467228941540431 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS005G031082F02AtanShifted : QI := ⟨((211497268502518464562462024346129217604470854236957357176294314003429599265138119051154133051605294117594707855204655796656668565257365314013275840996920222465417874439976223 : Rat) / (330448150634765625 * 2 ^ 520)), ((211497268503550057284565147084022517890768936545097448412480786606445735441555829395099678609945878883278433069474828100738578350235565794619904253820045057844118989860195041 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G031082F02AtanPositive : QI := ⟨((1570146806762642014251817055059469671103802818372743056040425546214524814880344297728639240443891609692619784314975409930817515146666903082849616667611873722423951758766421279 : Rat) / (330448150634765625 * 2 ^ 520)), ((1570146806763673606979591327025543037179898751830636962807827351162310560804541810367811337804503293124638774964200211187163336111896101386479713977400745001267544548235234017 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS005G031082F02AtanValue : QI := ⟨((380521346267 : Rat) / 274877906944), ((761042692535 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_bd68b4f30b69f2f7 : q11EdgeS005G031082F02AtanSeries.lo = N3.frac (-695885813618903965007947846738140626556211691802858103564584392661443164261264648202650159295868847897930744542384522044361942554592617726480713724854132843441) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3621bb9abe30033a : q11EdgeS005G031082F02AtanSeries.hi = N3.frac (-695885813608086931330014330350401136808570998528272087981668319014637237431582693672597622632516356005919635194490860138108347926631083428053581467228941540431) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F02AtanSeries_exact : atser q11EdgeS005G031082F02AtanRatio = q11EdgeS005G031082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G031082F02AtanRatio q11EdgeS005G031082F02AtanDown q11EdgeS005G031082F02AtanUp q11EdgeS005G031082F02AtanH0 q11EdgeS005G031082F02AtanP6 q11EdgeS005G031082F02AtanSeries
    q11EdgeS005G031082F02AtanDown_exact q11EdgeS005G031082F02AtanUp_exact q11EdgeS005G031082F02AtanH0_exact q11EdgeS005G031082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F02AtanDown = N3.frac (-64406964037) (1099511627776) := by simp only [q11EdgeS005G031082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082F02AtanUp = N3.frac (-16101741009) (274877906944) := by simp only [q11EdgeS005G031082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082F02AtanH0 = N3.frac (8937282826210648480470116569601354498792148364599307090814672221121966527834258186770290543672262089857426655323440186051613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3cce7ae0fff61b2d
  have hBridge7 : q11EdgeS005G031082F02AtanP6 = N3.frac (5095583687401884603875541208273074499450136524125870983780338457530187764875281877282067378562515937529242676678451251276097619281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fe0650925ec484b4
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-64406964037 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G031082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-64406964037 : Int) * (8937282826210648480470116569601354498792148364599307090814672221121966527834258186770290543672262089857426655323440186051613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-575623253576246957668087494751512246630194059656715935713219686777745409948938826531886932226340562335885741046782006666146827516841681 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanH0) = N3.frac (-575623253576246957668087494751512246630194059656715935713219686777745409948938826531886932226340562335885741046782006666146827516841681) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G031082F02AtanDown) = N3.frac (64406964037) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-64406964037) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (64406964037 : Int) * (5095583687401884603875541208273074499450136524125870983780338457530187764875281877282067378562515937529242676678451251276097619281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (328191075302017031647835973425155436161506719384115155313642069341834855214179691660343960956086828744685271712674628353797269722732684797397 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G031082F02AtanDown) * q11EdgeS005G031082F02AtanP6) = N3.frac (328191075302017031647835973425155436161506719384115155313642069341834855214179691660343960956086828744685271712674628353797269722732684797397) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (328191075302017031647835973425155436161506719384115155313642069341834855214179691660343960956086828744685271712674628353797269722732684797397 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (25245467330924387049833536417319648935500516875701165793357082257064219631859976281564920073545140672668097824051894488753636132517898830569 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G031082F02AtanDown) * q11EdgeS005G031082F02AtanP6) / (13 : Rat)) = N3.frac (25245467330924387049833536417319648935500516875701165793357082257064219631859976281564920073545140672668097824051894488753636132517898830569) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-575623253576246957668087494751512246630194059656715935713219686777745409948938826531886932226340562335885741046782006666146827516841681 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (25245467330924387049833536417319648935500516875701165793357082257064219631859976281564920073545140672668097824051894488753636132517898830569 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-695885813618903965007947846738140626556211691802858103564584392661443164261264648202650159295868847897930744542384522044361942554592617726480713724854132843441 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanH0) - (((-q11EdgeS005G031082F02AtanDown) * q11EdgeS005G031082F02AtanP6) / (13 : Rat))) = N3.frac (-695885813618903965007947846738140626556211691802858103564584392661443164261264648202650159295868847897930744542384522044361942554592617726480713724854132843441) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-575623253576246957668087494751512246630194059656715935713219686777745409948938826531886932226340562335885741046782006666146827516841681 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (25245467330924387049833536417319648935500516875701165793357082257064219631859976281564920073545140672668097824051894488753636132517898830569 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-695885813618903790056859243432138371209804319777690980546002444052364216296684606747608110506233216653034634874559660454444021874963810663782315375815237000271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanH0) + (((-q11EdgeS005G031082F02AtanDown) * q11EdgeS005G031082F02AtanP6) / (13 : Rat))) = N3.frac (-695885813618903790056859243432138371209804319777690980546002444052364216296684606747608110506233216653034634874559660454444021874963810663782315375815237000271) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-16101741009 : Int) * 1099511627776 - (-64406964037 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G031082F02AtanUp - q11EdgeS005G031082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-695885813618903790056859243432138371209804319777690980546002444052364216296684606747608110506233216653034634874559660454444021874963810663782315375815237000271 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-695885813608086931330014330350401136808570998528272087981668319014637237431582693672597622632516356005919635194490860138108347926631083428053581467228941540431 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanH0) + (((-q11EdgeS005G031082F02AtanDown) * q11EdgeS005G031082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G031082F02AtanUp - q11EdgeS005G031082F02AtanDown)) = N3.frac (-695885813608086931330014330350401136808570998528272087981668319014637237431582693672597622632516356005919635194490860138108347926631083428053581467228941540431) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G031082F02AtanSeries.lo = N3.frac (-695885813618903965007947846738140626556211691802858103564584392661443164261264648202650159295868847897930744542384522044361942554592617726480713724854132843441) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd68b4f30b69f2f7
  have hBridge53 : q11EdgeS005G031082F02AtanSeries.hi = N3.frac (-695885813608086931330014330350401136808570998528272087981668319014637237431582693672597622632516356005919635194490860138108347926631083428053581467228941540431) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3621bb9abe30033a
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-695885813618903965007947846738140626556211691802858103564584392661443164261264648202650159295868847897930744542384522044361942554592617726480713724854132843441 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-695885813618903965007947846738140626556211691802858103564584392661443164261264648202650159295868847897930744542384522044361942554592617726480713724854132843441 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanH0) - (((-q11EdgeS005G031082F02AtanDown) * q11EdgeS005G031082F02AtanP6) / (13 : Rat))) = q11EdgeS005G031082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-695885813608086931330014330350401136808570998528272087981668319014637237431582693672597622632516356005919635194490860138108347926631083428053581467228941540431 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-695885813608086931330014330350401136808570998528272087981668319014637237431582693672597622632516356005919635194490860138108347926631083428053581467228941540431 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G031082F02AtanDown * q11EdgeS005G031082F02AtanH0) + (((-q11EdgeS005G031082F02AtanDown) * q11EdgeS005G031082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G031082F02AtanUp - q11EdgeS005G031082F02AtanDown)) = q11EdgeS005G031082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9118cc78eb1b25b1 : q11EdgeS005G031082F02AtanShifted.lo = N3.frac (211497268502518464562462024346129217604470854236957357176294314003429599265138119051154133051605294117594707855204655796656668565257365314013275840996920222465417874439976223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8cb5fac80697f16c : q11EdgeS005G031082F02AtanShifted.hi = N3.frac (211497268503550057284565147084022517890768936545097448412480786606445735441555829395099678609945878883278433069474828100738578350235565794619904253820045057844118989860195041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F02AtanShifted_exact : atanS q11EdgeS005G031082F02AtanReduced = q11EdgeS005G031082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G031082F02AtanReduced q11EdgeS005G031082F02AtanRatio q11EdgeS005G031082F02AtanIndex q11EdgeS005G031082F02AtanSeries q11EdgeS005G031082F02AtanShifted
    q11EdgeS005G031082F02AtanIndex_exact q11EdgeS005G031082F02AtanRatio_exact q11EdgeS005G031082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082F02AtanSeries.lo = N3.frac (-695885813618903965007947846738140626556211691802858103564584392661443164261264648202650159295868847897930744542384522044361942554592617726480713724854132843441) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd68b4f30b69f2f7
  have hBridge9 : q11EdgeS005G031082F02AtanSeries.hi = N3.frac (-695885813608086931330014330350401136808570998528272087981668319014637237431582693672597622632516356005919635194490860138108347926631083428053581467228941540431) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3621bb9abe30033a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-695885813618903965007947846738140626556211691802858103564584392661443164261264648202650159295868847897930744542384522044361942554592617726480713724854132843441 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (211497268502518464562462024346129217604470854236957357176294314003429599265138119051154133051605294117594707855204655796656668565257365314013275840996920222465417874439976223 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G031082F02AtanSeries.lo) = N3.frac (211497268502518464562462024346129217604470854236957357176294314003429599265138119051154133051605294117594707855204655796656668565257365314013275840996920222465417874439976223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-695885813608086931330014330350401136808570998528272087981668319014637237431582693672597622632516356005919635194490860138108347926631083428053581467228941540431 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (211497268503550057284565147084022517890768936545097448412480786606445735441555829395099678609945878883278433069474828100738578350235565794619904253820045057844118989860195041 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G031082F02AtanSeries.hi) = N3.frac (211497268503550057284565147084022517890768936545097448412480786606445735441555829395099678609945878883278433069474828100738578350235565794619904253820045057844118989860195041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G031082F02AtanShifted.lo = N3.frac (211497268502518464562462024346129217604470854236957357176294314003429599265138119051154133051605294117594707855204655796656668565257365314013275840996920222465417874439976223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9118cc78eb1b25b1
  have hBridge21 : q11EdgeS005G031082F02AtanShifted.hi = N3.frac (211497268503550057284565147084022517890768936545097448412480786606445735441555829395099678609945878883278433069474828100738578350235565794619904253820045057844118989860195041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cb5fac80697f16c
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (211497268502518464562462024346129217604470854236957357176294314003429599265138119051154133051605294117594707855204655796656668565257365314013275840996920222465417874439976223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (211497268502518464562462024346129217604470854236957357176294314003429599265138119051154133051605294117594707855204655796656668565257365314013275840996920222465417874439976223 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G031082F02AtanSeries.lo) = q11EdgeS005G031082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (211497268503550057284565147084022517890768936545097448412480786606445735441555829395099678609945878883278433069474828100738578350235565794619904253820045057844118989860195041 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (211497268503550057284565147084022517890768936545097448412480786606445735441555829395099678609945878883278433069474828100738578350235565794619904253820045057844118989860195041 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G031082F02AtanSeries.hi) = q11EdgeS005G031082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G031082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e62debf9b911a6ae : q11EdgeS005G031082F02AtanPositive.lo = N3.frac (1570146806762642014251817055059469671103802818372743056040425546214524814880344297728639240443891609692619784314975409930817515146666903082849616667611873722423951758766421279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88fe9f61db704a7f : q11EdgeS005G031082F02AtanPositive.hi = N3.frac (1570146806763673606979591327025543037179898751830636962807827351162310560804541810367811337804503293124638774964200211187163336111896101386479713977400745001267544548235234017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G031082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082F02AtanPositive_exact : atanP q11EdgeS005G031082F02AtanMagnitude = q11EdgeS005G031082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082F02AtanMagnitude q11EdgeS005G031082F02AtanReduced q11EdgeS005G031082F02AtanShifted q11EdgeS005G031082F02AtanPositive
    q11EdgeS005G031082F02AtanReduced_exact q11EdgeS005G031082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F02AtanMagnitude = N3.frac (1119857840464792985861) (211271702365625000000) := by simp only [q11EdgeS005G031082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 211271702365625000000 < (1119857840464792985861 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G031082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G031082F02AtanShifted.lo = N3.frac (211497268502518464562462024346129217604470854236957357176294314003429599265138119051154133051605294117594707855204655796656668565257365314013275840996920222465417874439976223) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9118cc78eb1b25b1
  have hBridge24 : q11EdgeS005G031082F02AtanShifted.hi = N3.frac (211497268503550057284565147084022517890768936545097448412480786606445735441555829395099678609945878883278433069474828100738578350235565794619904253820045057844118989860195041) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cb5fac80697f16c
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (211497268503550057284565147084022517890768936545097448412480786606445735441555829395099678609945878883278433069474828100738578350235565794619904253820045057844118989860195041 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1570146806762642014251817055059469671103802818372743056040425546214524814880344297728639240443891609692619784314975409930817515146666903082849616667611873722423951758766421279 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082F02AtanShifted.hi) = N3.frac (1570146806762642014251817055059469671103802818372743056040425546214524814880344297728639240443891609692619784314975409930817515146666903082849616667611873722423951758766421279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (211497268502518464562462024346129217604470854236957357176294314003429599265138119051154133051605294117594707855204655796656668565257365314013275840996920222465417874439976223 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1570146806763673606979591327025543037179898751830636962807827351162310560804541810367811337804503293124638774964200211187163336111896101386479713977400745001267544548235234017 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082F02AtanShifted.lo) = N3.frac (1570146806763673606979591327025543037179898751830636962807827351162310560804541810367811337804503293124638774964200211187163336111896101386479713977400745001267544548235234017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G031082F02AtanPositive.lo = N3.frac (1570146806762642014251817055059469671103802818372743056040425546214524814880344297728639240443891609692619784314975409930817515146666903082849616667611873722423951758766421279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e62debf9b911a6ae
  have hBridge46 : q11EdgeS005G031082F02AtanPositive.hi = N3.frac (1570146806763673606979591327025543037179898751830636962807827351162310560804541810367811337804503293124638774964200211187163336111896101386479713977400745001267544548235234017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88fe9f61db704a7f
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1570146806762642014251817055059469671103802818372743056040425546214524814880344297728639240443891609692619784314975409930817515146666903082849616667611873722423951758766421279 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1570146806762642014251817055059469671103802818372743056040425546214524814880344297728639240443891609692619784314975409930817515146666903082849616667611873722423951758766421279 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082F02AtanShifted.hi) = q11EdgeS005G031082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1570146806763673606979591327025543037179898751830636962807827351162310560804541810367811337804503293124638774964200211187163336111896101386479713977400745001267544548235234017 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1570146806763673606979591327025543037179898751830636962807827351162310560804541810367811337804503293124638774964200211187163336111896101386479713977400745001267544548235234017 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082F02AtanShifted.lo) = q11EdgeS005G031082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G031082F02AtanValue_exact : atanI q11EdgeS005G031082F02AtanArgument = q11EdgeS005G031082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G031082F02AtanArgument q11EdgeS005G031082F02AtanMagnitude q11EdgeS005G031082F02AtanPositive q11EdgeS005G031082F02AtanValue
    q11EdgeS005G031082F02AtanMagnitude_exact q11EdgeS005G031082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F02AtanArgument = N3.frac (1119857840464792985861) (211271702365625000000) := by simp only [q11EdgeS005G031082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 211271702365625000000 ≤ (1119857840464792985861 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G031082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082F02AtanPositive.lo = N3.frac (1570146806762642014251817055059469671103802818372743056040425546214524814880344297728639240443891609692619784314975409930817515146666903082849616667611873722423951758766421279) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e62debf9b911a6ae
  have hBridge10 : q11EdgeS005G031082F02AtanPositive.hi = N3.frac (1570146806763673606979591327025543037179898751830636962807827351162310560804541810367811337804503293124638774964200211187163336111896101386479713977400745001267544548235234017) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88fe9f61db704a7f
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1522085385068 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1570146806762642014251817055059469671103802818372743056040425546214524814880344297728639240443891609692619784314975409930817515146666903082849616667611873722423951758766421279 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 371759055175598343799545312219966289901839318507734657502830451901503367668963203750133386105910235602570396864767217477383548026587444191308161695002278651765938243453845504 rfl
  have hInt13 : (1570146806762642014251817055059469671103802818372743056040425546214524814880344297728639240443891609692619784314975409930817515146666903082849616667611873722423951758766421279 : Int) * 1099511627776 < ((1522085385068 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 762470790460414814160024917730796816341227150446187292053130007143806992785256529516919700885015554850211839185432347127310231366561844501670173114716505348234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS005G031082F02AtanPositive.lo) = N3.frac (1522085385068) 1099511627776 := root129_rdn_cert (1522085385068 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1522085385070 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1570146806763673606979591327025543037179898751830636962807827351162310560804541810367811337804503293124638774964200211187163336111896101386479713977400745001267544548235234017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 371777408856559000750625663636980863081882636091753480327226180860957635641189980449185616497795092023472422729451111926913092381264338369570225576336993508716702187957256191 rfl
  have hInt17 : (1570146806763673606979591327025543037179898751830636962807827351162310560804541810367811337804503293124638774964200211187163336111896101386479713977400745001267544548235234017 : Int) * 1099511627776 ≤ (1522085385070 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 762452436779454157208944566313782243161183832862168469228734278184352724813029752817867470493130698429309813320748452677780687011884950323408109233381790491283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS005G031082F02AtanPositive.hi) = N3.frac (1522085385070) 1099511627776 := root129_rup_cert (1522085385070 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G031082F02AtanValue.lo = N3.frac (380521346267) (274877906944) := by simp only [q11EdgeS005G031082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G031082F02AtanValue.hi = N3.frac (761042692535) (549755813888) := by simp only [q11EdgeS005G031082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1522085385068 : Int) * 274877906944 = (380521346267 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G031082F02AtanPositive.lo) = q11EdgeS005G031082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1522085385070 : Int) * 549755813888 = (761042692535 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G031082F02AtanPositive.hi) = q11EdgeS005G031082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G031082F02 : EV := ⟨⟨((482965376021 : Rat) / 1099511627776), ((482965376033 : Rat) / 1099511627776)⟩, ⟨((252181490499 : Rat) / 274877906944), ((63045372625 : Rat) / 68719476736)⟩, ⟨((380521346267 : Rat) / 274877906944), ((761042692535 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G031082F02AtU_exact : edge q11EdgeS005G031082F02U q11EdgeS005G031082Y = q11EdgeS005G031082F02 := by
  refine q11Edge082_exact q11EdgeS005G031082F02U q11EdgeS005G031082Y q11EdgeS005G031082F02LogArgument q11EdgeS005G031082F02AtanArgument q11EdgeS005G031082F02LogValue q11EdgeS005G031082F02AtanValue q11EdgeS005G031082F02
    q11EdgeS005G031082F02LogArgument_exact q11EdgeS005G031082F02AtanArgument_exact q11EdgeS005G031082F02LogValue_exact q11EdgeS005G031082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082F02U = N3.frac (1119857840464792985861) (455325664616049445000) := by simp only [q11EdgeS005G031082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 455325664616049445000 ≤ (1119857840464792985861 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G031082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91065132923209889 ≤ (42254340473125000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G031082F02LogValue.lo = N3.frac (252181490499) (137438953472) := by simp only [q11EdgeS005G031082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G031082F02LogValue.hi = N3.frac (63045372625) (34359738368) := by simp only [q11EdgeS005G031082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (252181490499 : Int) * (274877906944 : Int) = (252181490499 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F02LogValue.lo) = N3.frac (252181490499) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (63045372625 : Int) * (68719476736 : Int) = (63045372625 : Int) * 2 * 34359738368 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F02LogValue.hi) = N3.frac (63045372625) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G031082F02AtanValue.lo = N3.frac (380521346267) (274877906944) := by simp only [q11EdgeS005G031082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G031082F02AtanValue.hi = N3.frac (761042692535) (549755813888) := by simp only [q11EdgeS005G031082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((252181490499 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-22696416445 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F02LogValue.lo) - (1 : Rat)) = N3.frac (-22696416445) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25031793133509078566322569216000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1119857840464792985861 : Int) * (-22696416445 : Int) * (25031793133509078566322569216000 : Int) = (-5083351981277462793563250576829 : Int) * 455325664616049445000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F02LogValue.lo) - (1 : Rat))) = N3.frac (-5083351981277462793563250576829) (25031793133509078566322569216000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3128974141688634820790321152 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42254340473125000 : Int) * (380521346267 : Int) * (3128974141688634820790321152 : Int) = (2009834815307213841571796875 : Int) * 91065132923209889 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G031082Y * q11EdgeS005G031082F02AtanValue.lo) = N3.frac (2009834815307213841571796875) (3128974141688634820790321152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25031793133509078566322569216000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3128974141688634820790321152 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25031793133509078566322569216000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-5083351981277462793563250576829 : Int) * 3128974141688634820790321152 + (2009834815307213841571796875 : Int) * 25031793133509078566322569216000) * (25031793133509078566322569216000 : Int) = (10995326541180247939011124423171 : Int) * 25031793133509078566322569216000 * 3128974141688634820790321152 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F02AtanValue.lo)) = N3.frac (10995326541180247939011124423171) (25031793133509078566322569216000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((63045372625 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-5674104111 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F02LogValue.hi) - (1 : Rat)) = N3.frac (-5674104111) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (31289741416886348207903211520000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1119857840464792985861 : Int) * (-5674104111 : Int) * (31289741416886348207903211520000 : Int) = (-6354189976316864031837864974571 : Int) * 455325664616049445000 * 68719476736 := by decide +kernel
  have hBridge67 : (q11EdgeS005G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F02LogValue.hi) - (1 : Rat))) = N3.frac (-6354189976316864031837864974571) (31289741416886348207903211520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (42254340473125000 : Int) * (761042692535 : Int) * (6257948283377269641580642304 : Int) = (4019669630619709475702734375 : Int) * 91065132923209889 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G031082Y * q11EdgeS005G031082F02AtanValue.hi) = N3.frac (4019669630619709475702734375) (6257948283377269641580642304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (31289741416886348207903211520000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (6257948283377269641580642304 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (31289741416886348207903211520000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-6354189976316864031837864974571 : Int) * 6257948283377269641580642304 + (4019669630619709475702734375 : Int) * 31289741416886348207903211520000) * (31289741416886348207903211520000 : Int) = (13744158176781683346675806900429 : Int) * 31289741416886348207903211520000 * 6257948283377269641580642304 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F02AtanValue.hi)) = N3.frac (13744158176781683346675806900429) (31289741416886348207903211520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25031793133509078566322569216000 : Nat) := by decide +kernel
  have hInt79 : (482965376021 : Int) * 25031793133509078566322569216000 ≤ (10995326541180247939011124423171 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (10995326541180247939011124423171 : Int) * 1099511627776 < ((482965376021 : Int)+1) * 25031793133509078566322569216000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F02AtanValue.lo))) = N3.frac (482965376021) 1099511627776 := root129_rdn_cert (482965376021 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (31289741416886348207903211520000 : Nat) := by decide +kernel
  have hInt83 : ((482965376033 : Int)-1) * 31289741416886348207903211520000 < (13744158176781683346675806900429 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (13744158176781683346675806900429 : Int) * 1099511627776 ≤ (482965376033 : Int) * 31289741416886348207903211520000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F02AtanValue.hi))) = N3.frac (482965376033) 1099511627776 := root129_rup_cert (482965376033 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G031082F02.g.lo = N3.frac (482965376021) (1099511627776) := by simp only [q11EdgeS005G031082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (482965376021 : Int) * 1099511627776 = (482965376021 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F02AtanValue.lo))) = q11EdgeS005G031082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G031082F02.g.hi = N3.frac (482965376033) (1099511627776) := by simp only [q11EdgeS005G031082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (482965376033 : Int) * 1099511627776 = (482965376033 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082F02AtanValue.hi))) = q11EdgeS005G031082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G031082F02.l.lo = N3.frac (252181490499) (274877906944) := by simp only [q11EdgeS005G031082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (252181490499 : Int) * 274877906944 = (252181490499 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F02LogValue.lo) = q11EdgeS005G031082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G031082F02.l.hi = N3.frac (63045372625) (68719476736) := by simp only [q11EdgeS005G031082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (63045372625 : Int) * 68719476736 = (63045372625 : Int) * 68719476736 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082F02LogValue.hi) = q11EdgeS005G031082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G031082F02.a.lo = N3.frac (380521346267) (274877906944) := by simp only [q11EdgeS005G031082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (380521346267 : Int) * 274877906944 = (380521346267 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G031082F02AtanValue.lo = q11EdgeS005G031082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G031082F02.a.hi = N3.frac (761042692535) (549755813888) := by simp only [q11EdgeS005G031082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (761042692535 : Int) * 549755813888 = (761042692535 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G031082F02AtanValue.hi = q11EdgeS005G031082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G031082F02_exact : edge (q11EdgeS005G031082X + frequencyEdge 2) q11EdgeS005G031082Y = q11EdgeS005G031082F02 := by
  rw [q11EdgeS005G031082F02U_exact]
  exact q11EdgeS005G031082F02AtU_exact

end Li2Lean.P0.Q11Data
end
