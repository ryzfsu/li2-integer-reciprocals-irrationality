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

def q11EdgeS005G031082P04U : Rat := ((-359950569537367710389 : Rat) / 455325664616049445000)
def q11EdgeS005G031082P04LogArgument : Rat := ((174200144730744623743441219475716178531321 : Rat) / 207321460858047141582429878684808025000000)
def q11EdgeS005G031082P04AtanArgument : Rat := ((-359950569537367710389 : Rat) / 211271702365625000000)
theorem q11EdgeS005G031082P04U_exact : q11EdgeS005G031082X - pinnedEdge 4 = q11EdgeS005G031082P04U := by
  have hBridge1 : q11EdgeS005G031082X = N3.frac (-18456321075330626639) (455325664616049445000) := by simp only [q11EdgeS005G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-18456321075330626639 : Int) * 32 - (24 : Int) * 455325664616049445000) * (455325664616049445000 : Int) = (-359950569537367710389 : Int) * 455325664616049445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082X - pinnedEdge 4) = N3.frac (-359950569537367710389) (455325664616049445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G031082P04U = N3.frac (-359950569537367710389) (455325664616049445000) := by simp only [q11EdgeS005G031082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-359950569537367710389 : Int) * 455325664616049445000 = (-359950569537367710389 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G031082X - pinnedEdge 4) = q11EdgeS005G031082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G031082P04LogArgument_exact : q11EdgeS005G031082P04U ^ 2 + q11EdgeS005G031082Y ^ 2 = q11EdgeS005G031082P04LogArgument := by
  have hBridge1 : q11EdgeS005G031082P04U = N3.frac (-359950569537367710389) (455325664616049445000) := by simp only [q11EdgeS005G031082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-359950569537367710389 : Int) * (-359950569537367710389 : Int) * (207321460858047141582429878684808025000000 : Int) = (129564412510275387522259578850716178531321 : Int) * 455325664616049445000 * 455325664616049445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P04U * q11EdgeS005G031082P04U) = N3.frac (129564412510275387522259578850716178531321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P04U ^ 2) = (q11EdgeS005G031082P04U * q11EdgeS005G031082P04U) := pow_two q11EdgeS005G031082P04U
  have hBridge8 : (q11EdgeS005G031082P04U ^ 2) = N3.frac (129564412510275387522259578850716178531321) (207321460858047141582429878684808025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((129564412510275387522259578850716178531321 : Int) * 8292858434321885663297195147392321 + (1785429288818769448847265625000000 : Int) * 207321460858047141582429878684808025000000) * (207321460858047141582429878684808025000000 : Int) = (174200144730744623743441219475716178531321 : Int) * 207321460858047141582429878684808025000000 * 8292858434321885663297195147392321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G031082P04U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = N3.frac (174200144730744623743441219475716178531321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G031082P04LogArgument = N3.frac (174200144730744623743441219475716178531321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (174200144730744623743441219475716178531321 : Int) * 207321460858047141582429878684808025000000 = (174200144730744623743441219475716178531321 : Int) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G031082P04U ^ 2) + (q11EdgeS005G031082Y ^ 2)) = q11EdgeS005G031082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G031082P04AtanArgument_exact : q11EdgeS005G031082P04U / q11EdgeS005G031082Y = q11EdgeS005G031082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G031082P04U = N3.frac (-359950569537367710389) (455325664616049445000) := by simp only [q11EdgeS005G031082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082Y = N3.frac (42254340473125000) (91065132923209889) := by simp only [q11EdgeS005G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42254340473125000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-359950569537367710389 : Int) * 91065132923209889 * (211271702365625000000 : Int) = (-359950569537367710389 : Int) * 455325664616049445000 * (42254340473125000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P04U / q11EdgeS005G031082Y) = N3.frac (-359950569537367710389) (211271702365625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G031082P04AtanArgument = N3.frac (-359950569537367710389) (211271702365625000000) := by simp only [q11EdgeS005G031082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-359950569537367710389 : Int) * 211271702365625000000 = (-359950569537367710389 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P04U / q11EdgeS005G031082Y) = q11EdgeS005G031082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G031082P04LogK : Int := 0
def q11EdgeS005G031082P04LogDown : Rat := ((923855561787 : Rat) / 1099511627776)
def q11EdgeS005G031082P04LogUp : Rat := ((230963890447 : Rat) / 274877906944)
def q11EdgeS005G031082P04LogY : Rat := ((-175656065989 : Rat) / 2023367189563)
theorem q11EdgeS005G031082P04LogK_exact : logRed q11EdgeS005G031082P04LogArgument = q11EdgeS005G031082P04LogK := by
  have hBridge1 : q11EdgeS005G031082P04LogArgument = N3.frac (174200144730744623743441219475716178531321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (207321460858047141582429878684808025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (23620292645795432598995075426627295003081 : Int) * 174200144730744623743441219475716178531321 + (-19846755760115982039663659160297405490910 : Int) * 207321460858047141582429878684808025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G031082P04LogArgument.num = (174200144730744623743441219475716178531321 : Int) ∧ q11EdgeS005G031082P04LogArgument.den = (207321460858047141582429878684808025000000 : Nat) := N3.canonical hInt2 (23620292645795432598995075426627295003081) (-19846755760115982039663659160297405490910) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 174200144730744623743441219475716178531321 := by decide +kernel
  have hInt6 : (174200144730744623743441219475716178531321 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 174200144730744623743441219475716178531321 = 136 := N3.log2 hInt5 hInt6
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
  have hInt22 : (174200144730744623743441219475716178531321 : Int) * 2 * (103660730429023570791214939342404012500000 : Int) = (174200144730744623743441219475716178531321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G031082P04LogArgument / pow2z (-1 : Int)) = N3.frac (174200144730744623743441219475716178531321) (103660730429023570791214939342404012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : 0 < (103660730429023570791214939342404012500000 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 103660730429023570791214939342404012500000 < (174200144730744623743441219475716178531321 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G031082P04LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (136 : Int) - 137 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G031082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G031082P04LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 174200144730744623743441219475716178531321 : Int) - (Nat.log2 207321460858047141582429878684808025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G031082P04LogArgument (-1) he hBridge43
theorem q11EdgeS005G031082P04LogDown_exact : rdn (q11EdgeS005G031082P04LogArgument / pow2z q11EdgeS005G031082P04LogK) = q11EdgeS005G031082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G031082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G031082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P04LogArgument = N3.frac (174200144730744623743441219475716178531321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (174200144730744623743441219475716178531321 : Int) * 1 * (207321460858047141582429878684808025000000 : Int) = (174200144730744623743441219475716178531321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P04LogArgument / pow2z q11EdgeS005G031082P04LogK) = N3.frac (174200144730744623743441219475716178531321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (207321460858047141582429878684808025000000 : Nat) := by decide +kernel
  have hInt17 : (923855561787 : Int) * 207321460858047141582429878684808025000000 ≤ (174200144730744623743441219475716178531321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (174200144730744623743441219475716178531321 : Int) * 1099511627776 < ((923855561787 : Int)+1) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G031082P04LogArgument / pow2z q11EdgeS005G031082P04LogK)) = N3.frac (923855561787) 1099511627776 := root129_rdn_cert (923855561787 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082P04LogDown = N3.frac (923855561787) (1099511627776) := by simp only [q11EdgeS005G031082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (923855561787 : Int) * 1099511627776 = (923855561787 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G031082P04LogArgument / pow2z q11EdgeS005G031082P04LogK)) = q11EdgeS005G031082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082P04LogUp_exact : rup (q11EdgeS005G031082P04LogArgument / pow2z q11EdgeS005G031082P04LogK) = q11EdgeS005G031082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G031082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G031082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G031082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P04LogArgument = N3.frac (174200144730744623743441219475716178531321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (207321460858047141582429878684808025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (174200144730744623743441219475716178531321 : Int) * 1 * (207321460858047141582429878684808025000000 : Int) = (174200144730744623743441219475716178531321 : Int) * 207321460858047141582429878684808025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P04LogArgument / pow2z q11EdgeS005G031082P04LogK) = N3.frac (174200144730744623743441219475716178531321) (207321460858047141582429878684808025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (207321460858047141582429878684808025000000 : Nat) := by decide +kernel
  have hInt17 : ((923855561788 : Int)-1) * 207321460858047141582429878684808025000000 < (174200144730744623743441219475716178531321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (174200144730744623743441219475716178531321 : Int) * 1099511627776 ≤ (923855561788 : Int) * 207321460858047141582429878684808025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G031082P04LogArgument / pow2z q11EdgeS005G031082P04LogK)) = N3.frac (923855561788) 1099511627776 := root129_rup_cert (923855561788 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G031082P04LogUp = N3.frac (230963890447) (274877906944) := by simp only [q11EdgeS005G031082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (923855561788 : Int) * 274877906944 = (230963890447 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G031082P04LogArgument / pow2z q11EdgeS005G031082P04LogK)) = q11EdgeS005G031082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G031082P04LogY_exact : logCoordinate q11EdgeS005G031082P04LogDown = q11EdgeS005G031082P04LogY := by
  have hBridge1 : q11EdgeS005G031082P04LogDown = N3.frac (923855561787) (1099511627776) := by simp only [q11EdgeS005G031082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((923855561787 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-175656065989 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G031082P04LogDown - (1 : Rat)) = N3.frac (-175656065989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((923855561787 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2023367189563 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G031082P04LogDown + (1 : Rat)) = N3.frac (2023367189563) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-175656065989 : Int) * 1099511627776 * (2023367189563 : Int) = (-175656065989 : Int) * 1099511627776 * (2023367189563 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G031082P04LogDown - (1 : Rat)) / (q11EdgeS005G031082P04LogDown + (1 : Rat))) = N3.frac (-175656065989) (2023367189563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G031082P04LogDown = ((q11EdgeS005G031082P04LogDown - (1 : Rat)) / (q11EdgeS005G031082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G031082P04LogDown = N3.frac (-175656065989) (2023367189563) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G031082P04LogY = N3.frac (-175656065989) (2023367189563) := by simp only [q11EdgeS005G031082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-175656065989 : Int) * 2023367189563 = (-175656065989 : Int) * 2023367189563 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G031082P04LogDown = q11EdgeS005G031082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G031082P04LogH0 : Rat := ((3995258552715881361842239161633694769500370054848459574668759001307041874244826490224426841422214707772987125660335693215493132 : Rat) / 3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785)
def q11EdgeS005G031082P04LogH1 : Rat := ((325948989425029246860271785111872426599902626295821246092384738351255509417830540219763610772990149507 : Rat) / 973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265)
def q11EdgeS005G031082P04LogH2 : Rat := ((47810891083408036749327439629284367320001835966270475557288322861173086409312 : Rat) / 237766934627941313049047027702185918510104641280789738351225525473740808719185)
def q11EdgeS005G031082P04LogH3 : Rat := ((1669121446595092575113501638896290761113618732909695 : Rat) / 11615343235631677018159463605943869126709422929119973)
def q11EdgeS005G031082P04LogH4 : Rat := ((45311858103469392240373748 : Rat) / 405307463596207244436965931)
def q11EdgeS005G031082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P04LogP1 : Rat := ((30855053518731922548121 : Rat) / 4094014783800073176130969)
def q11EdgeS005G031082P04LogP2 : Rat := ((952034327643811195111144481295803937560630641 : Rat) / 16760957049973559910764016747393750543592240878961)
def q11EdgeS005G031082P04LogP3 : Rat := ((29375070131119756657629624208613955648823000439810246997692429575561 : Rat) / 68619605953229816175771147965998822080838280311916230404394091045812643209)
def q11EdgeS005G031082P04LogP4 : Rat := ((906369361012203645119901107850869726892736486775770521195017356729658112935573949628070881 : Rat) / 280929681231058380099835733855413511356585929701717009733861874739167593104440131310358497852439521)
def q11EdgeS005G031082P04LogP5 : Rat := ((27966075141770398293540082853319597811547167553511049746206525236268711874176415715173728905071815097451121364601 : Rat) / 1150130268168194949196754057704757757719087979660313643795211574120344355199820904207128007298192136220415752019624847625849)
def q11EdgeS005G031082P04LogP6 : Rat := ((862894745208204077594063076359467262009174673558711066756708594796261769811082476226315221762146940689652169320502028397745586608464721 : Rat) / 4708650321176532829055135934141239301675961041719411030595154180816889246551308079905769161168484505501450944646335824941769555720554315795133817681)
theorem q11EdgeS005G031082P04LogH6_exact : hsum (q11EdgeS005G031082P04LogY ^ 2) 6 0 = q11EdgeS005G031082P04LogH6 := by
  have hBridge1 : q11EdgeS005G031082P04LogY = N3.frac (-175656065989) (2023367189563) := by simp only [q11EdgeS005G031082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-175656065989 : Int) * (-175656065989 : Int) * (4094014783800073176130969 : Int) = (30855053518731922548121 : Int) * 2023367189563 * 2023367189563 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) = N3.frac (30855053518731922548121) (4094014783800073176130969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P04LogY ^ 2) = (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) := pow_two q11EdgeS005G031082P04LogY
  have hBridge8 : (q11EdgeS005G031082P04LogY ^ 2) = N3.frac (30855053518731922548121) (4094014783800073176130969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G031082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G031082P04LogH5_exact : hsum (q11EdgeS005G031082P04LogY ^ 2) 5 1 = q11EdgeS005G031082P04LogH5 := by
  have hBridge1 : q11EdgeS005G031082P04LogY = N3.frac (-175656065989) (2023367189563) := by simp only [q11EdgeS005G031082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-175656065989 : Int) * (-175656065989 : Int) * (4094014783800073176130969 : Int) = (30855053518731922548121 : Int) * 2023367189563 * 2023367189563 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) = N3.frac (30855053518731922548121) (4094014783800073176130969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P04LogY ^ 2) = (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) := pow_two q11EdgeS005G031082P04LogY
  have hBridge8 : (q11EdgeS005G031082P04LogY ^ 2) = N3.frac (30855053518731922548121) (4094014783800073176130969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30855053518731922548121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4094014783800073176130969 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH6)) = q11EdgeS005G031082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P04LogY ^ 2) 5 0 q11EdgeS005G031082P04LogH6 q11EdgeS005G031082P04LogH5 q11EdgeS005G031082P04LogH6_exact hBridge32
theorem q11EdgeS005G031082P04LogH4_exact : hsum (q11EdgeS005G031082P04LogY ^ 2) 4 2 = q11EdgeS005G031082P04LogH4 := by
  have hBridge1 : q11EdgeS005G031082P04LogY = N3.frac (-175656065989) (2023367189563) := by simp only [q11EdgeS005G031082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-175656065989 : Int) * (-175656065989 : Int) * (4094014783800073176130969 : Int) = (30855053518731922548121 : Int) * 2023367189563 * 2023367189563 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) = N3.frac (30855053518731922548121) (4094014783800073176130969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P04LogY ^ 2) = (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) := pow_two q11EdgeS005G031082P04LogY
  have hBridge8 : (q11EdgeS005G031082P04LogY ^ 2) = N3.frac (30855053518731922548121) (4094014783800073176130969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P04LogH4 = N3.frac (45311858103469392240373748) (405307463596207244436965931) := by simp only [q11EdgeS005G031082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (45034162621800804937440659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30855053518731922548121 : Int) * (1 : Int) * (45034162621800804937440659 : Int) = (30855053518731922548121 : Int) * 4094014783800073176130969 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH5) = N3.frac (30855053518731922548121) (45034162621800804937440659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (45034162621800804937440659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (405307463596207244436965931 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 45034162621800804937440659 + (30855053518731922548121 : Int) * 9) * (405307463596207244436965931 : Int) = (45311858103469392240373748 : Int) * 9 * 45034162621800804937440659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH5)) = N3.frac (45311858103469392240373748) (405307463596207244436965931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (405307463596207244436965931 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (405307463596207244436965931 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (45311858103469392240373748 : Int) * 405307463596207244436965931 = (45311858103469392240373748 : Int) * 405307463596207244436965931 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH5)) = q11EdgeS005G031082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P04LogY ^ 2) 4 1 q11EdgeS005G031082P04LogH5 q11EdgeS005G031082P04LogH4 q11EdgeS005G031082P04LogH5_exact hBridge32
theorem q11EdgeS005G031082P04LogH3_exact : hsum (q11EdgeS005G031082P04LogY ^ 2) 3 3 = q11EdgeS005G031082P04LogH3 := by
  have hBridge1 : q11EdgeS005G031082P04LogY = N3.frac (-175656065989) (2023367189563) := by simp only [q11EdgeS005G031082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-175656065989 : Int) * (-175656065989 : Int) * (4094014783800073176130969 : Int) = (30855053518731922548121 : Int) * 2023367189563 * 2023367189563 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) = N3.frac (30855053518731922548121) (4094014783800073176130969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P04LogY ^ 2) = (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) := pow_two q11EdgeS005G031082P04LogY
  have hBridge8 : (q11EdgeS005G031082P04LogY ^ 2) = N3.frac (30855053518731922548121) (4094014783800073176130969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P04LogH3 = N3.frac (1669121446595092575113501638896290761113618732909695) (11615343235631677018159463605943869126709422929119973) := by simp only [q11EdgeS005G031082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P04LogH4 = N3.frac (45311858103469392240373748) (405307463596207244436965931) := by simp only [q11EdgeS005G031082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (405307463596207244436965931 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1659334747947382431165637657991981303815631847017139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30855053518731922548121 : Int) * (45311858103469392240373748 : Int) * (1659334747947382431165637657991981303815631847017139 : Int) = (1398099806815734849694854414901351042569555127508 : Int) * 4094014783800073176130969 * 405307463596207244436965931 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH4) = N3.frac (1398099806815734849694854414901351042569555127508) (1659334747947382431165637657991981303815631847017139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1659334747947382431165637657991981303815631847017139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11615343235631677018159463605943869126709422929119973 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1659334747947382431165637657991981303815631847017139 + (1398099806815734849694854414901351042569555127508 : Int) * 7) * (11615343235631677018159463605943869126709422929119973 : Int) = (1669121446595092575113501638896290761113618732909695 : Int) * 7 * 1659334747947382431165637657991981303815631847017139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH4)) = N3.frac (1669121446595092575113501638896290761113618732909695) (11615343235631677018159463605943869126709422929119973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11615343235631677018159463605943869126709422929119973 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11615343235631677018159463605943869126709422929119973 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1669121446595092575113501638896290761113618732909695 : Int) * 11615343235631677018159463605943869126709422929119973 = (1669121446595092575113501638896290761113618732909695 : Int) * 11615343235631677018159463605943869126709422929119973 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH4)) = q11EdgeS005G031082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P04LogY ^ 2) 3 2 q11EdgeS005G031082P04LogH4 q11EdgeS005G031082P04LogH3 q11EdgeS005G031082P04LogH4_exact hBridge32
theorem q11EdgeS005G031082P04LogH2_exact : hsum (q11EdgeS005G031082P04LogY ^ 2) 2 4 = q11EdgeS005G031082P04LogH2 := by
  have hBridge1 : q11EdgeS005G031082P04LogY = N3.frac (-175656065989) (2023367189563) := by simp only [q11EdgeS005G031082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-175656065989 : Int) * (-175656065989 : Int) * (4094014783800073176130969 : Int) = (30855053518731922548121 : Int) * 2023367189563 * 2023367189563 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) = N3.frac (30855053518731922548121) (4094014783800073176130969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P04LogY ^ 2) = (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) := pow_two q11EdgeS005G031082P04LogY
  have hBridge8 : (q11EdgeS005G031082P04LogY ^ 2) = N3.frac (30855053518731922548121) (4094014783800073176130969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P04LogH2 = N3.frac (47810891083408036749327439629284367320001835966270475557288322861173086409312) (237766934627941313049047027702185918510104641280789738351225525473740808719185) := by simp only [q11EdgeS005G031082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P04LogH3 = N3.frac (1669121446595092575113501638896290761113618732909695) (11615343235631677018159463605943869126709422929119973) := by simp only [q11EdgeS005G031082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11615343235631677018159463605943869126709422929119973 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47553386925588262609809405540437183702020928256157947670245105094748161743837 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30855053518731922548121 : Int) * (1669121446595092575113501638896290761113618732909695 : Int) * (47553386925588262609809405540437183702020928256157947670245105094748161743837 : Int) = (51500831563954827903606817769436723596181542022505577408643553284984933095 : Int) * 4094014783800073176130969 * 11615343235631677018159463605943869126709422929119973 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH3) = N3.frac (51500831563954827903606817769436723596181542022505577408643553284984933095) (47553386925588262609809405540437183702020928256157947670245105094748161743837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47553386925588262609809405540437183702020928256157947670245105094748161743837 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (237766934627941313049047027702185918510104641280789738351225525473740808719185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47553386925588262609809405540437183702020928256157947670245105094748161743837 + (51500831563954827903606817769436723596181542022505577408643553284984933095 : Int) * 5) * (237766934627941313049047027702185918510104641280789738351225525473740808719185 : Int) = (47810891083408036749327439629284367320001835966270475557288322861173086409312 : Int) * 5 * 47553386925588262609809405540437183702020928256157947670245105094748161743837 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH3)) = N3.frac (47810891083408036749327439629284367320001835966270475557288322861173086409312) (237766934627941313049047027702185918510104641280789738351225525473740808719185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (237766934627941313049047027702185918510104641280789738351225525473740808719185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (237766934627941313049047027702185918510104641280789738351225525473740808719185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47810891083408036749327439629284367320001835966270475557288322861173086409312 : Int) * 237766934627941313049047027702185918510104641280789738351225525473740808719185 = (47810891083408036749327439629284367320001835966270475557288322861173086409312 : Int) * 237766934627941313049047027702185918510104641280789738351225525473740808719185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH3)) = q11EdgeS005G031082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P04LogY ^ 2) 2 3 q11EdgeS005G031082P04LogH3 q11EdgeS005G031082P04LogH2 q11EdgeS005G031082P04LogH3_exact hBridge32
theorem q11EdgeS005G031082P04LogH1_exact : hsum (q11EdgeS005G031082P04LogY ^ 2) 1 5 = q11EdgeS005G031082P04LogH1 := by
  have hBridge1 : q11EdgeS005G031082P04LogY = N3.frac (-175656065989) (2023367189563) := by simp only [q11EdgeS005G031082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-175656065989 : Int) * (-175656065989 : Int) * (4094014783800073176130969 : Int) = (30855053518731922548121 : Int) * 2023367189563 * 2023367189563 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) = N3.frac (30855053518731922548121) (4094014783800073176130969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P04LogY ^ 2) = (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) := pow_two q11EdgeS005G031082P04LogY
  have hBridge8 : (q11EdgeS005G031082P04LogY ^ 2) = N3.frac (30855053518731922548121) (4094014783800073176130969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P04LogH1 = N3.frac (325948989425029246860271785111872426599902626295821246092384738351255509417830540219763610772990149507) (973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265) := by simp only [q11EdgeS005G031082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P04LogH2 = N3.frac (47810891083408036749327439629284367320001835966270475557288322861173086409312) (237766934627941313049047027702185918510104641280789738351225525473740808719185) := by simp only [q11EdgeS005G031082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (237766934627941313049047027702185918510104641280789738351225525473740808719185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30855053518731922548121 : Int) * (47810891083408036749327439629284367320001835966270475557288322861173086409312 : Int) * (973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265 : Int) = (1475207603156817844961512508869820983045877490338099849774273027516939382202188556299545753422502752 : Int) * 4094014783800073176130969 * 237766934627941313049047027702185918510104641280789738351225525473740808719185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH2) = N3.frac (1475207603156817844961512508869820983045877490338099849774273027516939382202188556299545753422502752) (973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265 + (1475207603156817844961512508869820983045877490338099849774273027516939382202188556299545753422502752 : Int) * 3) * (973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265 : Int) = (325948989425029246860271785111872426599902626295821246092384738351255509417830540219763610772990149507 : Int) * 3 * 973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH2)) = N3.frac (325948989425029246860271785111872426599902626295821246092384738351255509417830540219763610772990149507) (973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (325948989425029246860271785111872426599902626295821246092384738351255509417830540219763610772990149507 : Int) * 973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265 = (325948989425029246860271785111872426599902626295821246092384738351255509417830540219763610772990149507 : Int) * 973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH2)) = q11EdgeS005G031082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P04LogY ^ 2) 1 4 q11EdgeS005G031082P04LogH2 q11EdgeS005G031082P04LogH1 q11EdgeS005G031082P04LogH2_exact hBridge32
theorem q11EdgeS005G031082P04LogH0_exact : hsum (q11EdgeS005G031082P04LogY ^ 2) 0 6 = q11EdgeS005G031082P04LogH0 := by
  have hBridge1 : q11EdgeS005G031082P04LogY = N3.frac (-175656065989) (2023367189563) := by simp only [q11EdgeS005G031082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-175656065989 : Int) * (-175656065989 : Int) * (4094014783800073176130969 : Int) = (30855053518731922548121 : Int) * 2023367189563 * 2023367189563 := by decide +kernel
  have hBridge6 : (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) = N3.frac (30855053518731922548121) (4094014783800073176130969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P04LogY ^ 2) = (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) := pow_two q11EdgeS005G031082P04LogY
  have hBridge8 : (q11EdgeS005G031082P04LogY ^ 2) = N3.frac (30855053518731922548121) (4094014783800073176130969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G031082P04LogH0 = N3.frac (3995258552715881361842239161633694769500370054848459574668759001307041874244826490224426841422214707772987125660335693215493132) (3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785) := by simp only [q11EdgeS005G031082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G031082P04LogH1 = N3.frac (325948989425029246860271785111872426599902626295821246092384738351255509417830540219763610772990149507) (973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265) := by simp only [q11EdgeS005G031082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (30855053518731922548121 : Int) * (325948989425029246860271785111872426599902626295821246092384738351255509417830540219763610772990149507 : Int) * (3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785 : Int) = (10057173513085862875486351686709139003730205325472798918350896980048683477447057146728296133978955769246544912335596191926347 : Int) * 4094014783800073176130969 * 973421345465617287045930817809007816850570246416449438727831395971215710106885054990392195058702940265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH1) = N3.frac (10057173513085862875486351686709139003730205325472798918350896980048683477447057146728296133978955769246544912335596191926347) (3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785 + (10057173513085862875486351686709139003730205325472798918350896980048683477447057146728296133978955769246544912335596191926347 : Int) * 1) * (3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785 : Int) = (3995258552715881361842239161633694769500370054848459574668759001307041874244826490224426841422214707772987125660335693215493132 : Int) * 1 * 3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH1)) = N3.frac (3995258552715881361842239161633694769500370054848459574668759001307041874244826490224426841422214707772987125660335693215493132) (3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3995258552715881361842239161633694769500370054848459574668759001307041874244826490224426841422214707772987125660335693215493132 : Int) * 3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785 = (3995258552715881361842239161633694769500370054848459574668759001307041874244826490224426841422214707772987125660335693215493132 : Int) * 3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G031082P04LogY ^ 2) * q11EdgeS005G031082P04LogH1)) = q11EdgeS005G031082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G031082P04LogY ^ 2) 0 5 q11EdgeS005G031082P04LogH1 q11EdgeS005G031082P04LogH0 q11EdgeS005G031082P04LogH1_exact hBridge32
theorem q11EdgeS005G031082P04LogP0_exact : (q11EdgeS005G031082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P04LogP0 := by
  have hBridge1 : q11EdgeS005G031082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G031082P04LogP1_exact : (q11EdgeS005G031082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P04LogP1 := by
  have hBridge1 : q11EdgeS005G031082P04LogP1 = N3.frac (30855053518731922548121) (4094014783800073176130969) := by simp only [q11EdgeS005G031082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P04LogY = N3.frac (-175656065989) (2023367189563) := by simp only [q11EdgeS005G031082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-175656065989 : Int) * (-175656065989 : Int) * (4094014783800073176130969 : Int) = (30855053518731922548121 : Int) * 2023367189563 * 2023367189563 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) = N3.frac (30855053518731922548121) (4094014783800073176130969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P04LogY ^ 2) = (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) := pow_two q11EdgeS005G031082P04LogY
  have hBridge10 : (q11EdgeS005G031082P04LogY ^ 2) = N3.frac (30855053518731922548121) (4094014783800073176130969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (30855053518731922548121 : Int) * (4094014783800073176130969 : Int) = (30855053518731922548121 : Int) * 1 * 4094014783800073176130969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P04LogP0 * (q11EdgeS005G031082P04LogY ^ 2)) = N3.frac (30855053518731922548121) (4094014783800073176130969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30855053518731922548121 : Int) * 4094014783800073176130969 = (30855053518731922548121 : Int) * 4094014783800073176130969 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P04LogP0 * (q11EdgeS005G031082P04LogY ^ 2)) = q11EdgeS005G031082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P04LogY ^ 2) 0 q11EdgeS005G031082P04LogP0 q11EdgeS005G031082P04LogP1 q11EdgeS005G031082P04LogP0_exact hBridge19
theorem q11EdgeS005G031082P04LogP2_exact : (q11EdgeS005G031082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P04LogP2 := by
  have hBridge1 : q11EdgeS005G031082P04LogP2 = N3.frac (952034327643811195111144481295803937560630641) (16760957049973559910764016747393750543592240878961) := by simp only [q11EdgeS005G031082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P04LogP1 = N3.frac (30855053518731922548121) (4094014783800073176130969) := by simp only [q11EdgeS005G031082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P04LogY = N3.frac (-175656065989) (2023367189563) := by simp only [q11EdgeS005G031082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-175656065989 : Int) * (-175656065989 : Int) * (4094014783800073176130969 : Int) = (30855053518731922548121 : Int) * 2023367189563 * 2023367189563 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) = N3.frac (30855053518731922548121) (4094014783800073176130969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P04LogY ^ 2) = (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) := pow_two q11EdgeS005G031082P04LogY
  have hBridge10 : (q11EdgeS005G031082P04LogY ^ 2) = N3.frac (30855053518731922548121) (4094014783800073176130969) := hBridge9.trans hBridge8
  have hInt11 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16760957049973559910764016747393750543592240878961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30855053518731922548121 : Int) * (30855053518731922548121 : Int) * (16760957049973559910764016747393750543592240878961 : Int) = (952034327643811195111144481295803937560630641 : Int) * 4094014783800073176130969 * 4094014783800073176130969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P04LogP1 * (q11EdgeS005G031082P04LogY ^ 2)) = N3.frac (952034327643811195111144481295803937560630641) (16760957049973559910764016747393750543592240878961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16760957049973559910764016747393750543592240878961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16760957049973559910764016747393750543592240878961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (952034327643811195111144481295803937560630641 : Int) * 16760957049973559910764016747393750543592240878961 = (952034327643811195111144481295803937560630641 : Int) * 16760957049973559910764016747393750543592240878961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P04LogP1 * (q11EdgeS005G031082P04LogY ^ 2)) = q11EdgeS005G031082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P04LogY ^ 2) 1 q11EdgeS005G031082P04LogP1 q11EdgeS005G031082P04LogP2 q11EdgeS005G031082P04LogP1_exact hBridge19
theorem q11EdgeS005G031082P04LogP3_exact : (q11EdgeS005G031082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P04LogP3 := by
  have hBridge1 : q11EdgeS005G031082P04LogP3 = N3.frac (29375070131119756657629624208613955648823000439810246997692429575561) (68619605953229816175771147965998822080838280311916230404394091045812643209) := by simp only [q11EdgeS005G031082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P04LogP2 = N3.frac (952034327643811195111144481295803937560630641) (16760957049973559910764016747393750543592240878961) := by simp only [q11EdgeS005G031082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P04LogY = N3.frac (-175656065989) (2023367189563) := by simp only [q11EdgeS005G031082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-175656065989 : Int) * (-175656065989 : Int) * (4094014783800073176130969 : Int) = (30855053518731922548121 : Int) * 2023367189563 * 2023367189563 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) = N3.frac (30855053518731922548121) (4094014783800073176130969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P04LogY ^ 2) = (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) := pow_two q11EdgeS005G031082P04LogY
  have hBridge10 : (q11EdgeS005G031082P04LogY ^ 2) = N3.frac (30855053518731922548121) (4094014783800073176130969) := hBridge9.trans hBridge8
  have hInt11 : (16760957049973559910764016747393750543592240878961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (68619605953229816175771147965998822080838280311916230404394091045812643209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (952034327643811195111144481295803937560630641 : Int) * (30855053518731922548121 : Int) * (68619605953229816175771147965998822080838280311916230404394091045812643209 : Int) = (29375070131119756657629624208613955648823000439810246997692429575561 : Int) * 16760957049973559910764016747393750543592240878961 * 4094014783800073176130969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P04LogP2 * (q11EdgeS005G031082P04LogY ^ 2)) = N3.frac (29375070131119756657629624208613955648823000439810246997692429575561) (68619605953229816175771147965998822080838280311916230404394091045812643209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68619605953229816175771147965998822080838280311916230404394091045812643209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (68619605953229816175771147965998822080838280311916230404394091045812643209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29375070131119756657629624208613955648823000439810246997692429575561 : Int) * 68619605953229816175771147965998822080838280311916230404394091045812643209 = (29375070131119756657629624208613955648823000439810246997692429575561 : Int) * 68619605953229816175771147965998822080838280311916230404394091045812643209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P04LogP2 * (q11EdgeS005G031082P04LogY ^ 2)) = q11EdgeS005G031082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P04LogY ^ 2) 2 q11EdgeS005G031082P04LogP2 q11EdgeS005G031082P04LogP3 q11EdgeS005G031082P04LogP2_exact hBridge19
theorem q11EdgeS005G031082P04LogP4_exact : (q11EdgeS005G031082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P04LogP4 := by
  have hBridge1 : q11EdgeS005G031082P04LogP4 = N3.frac (906369361012203645119901107850869726892736486775770521195017356729658112935573949628070881) (280929681231058380099835733855413511356585929701717009733861874739167593104440131310358497852439521) := by simp only [q11EdgeS005G031082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P04LogP3 = N3.frac (29375070131119756657629624208613955648823000439810246997692429575561) (68619605953229816175771147965998822080838280311916230404394091045812643209) := by simp only [q11EdgeS005G031082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P04LogY = N3.frac (-175656065989) (2023367189563) := by simp only [q11EdgeS005G031082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-175656065989 : Int) * (-175656065989 : Int) * (4094014783800073176130969 : Int) = (30855053518731922548121 : Int) * 2023367189563 * 2023367189563 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) = N3.frac (30855053518731922548121) (4094014783800073176130969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P04LogY ^ 2) = (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) := pow_two q11EdgeS005G031082P04LogY
  have hBridge10 : (q11EdgeS005G031082P04LogY ^ 2) = N3.frac (30855053518731922548121) (4094014783800073176130969) := hBridge9.trans hBridge8
  have hInt11 : (68619605953229816175771147965998822080838280311916230404394091045812643209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (280929681231058380099835733855413511356585929701717009733861874739167593104440131310358497852439521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29375070131119756657629624208613955648823000439810246997692429575561 : Int) * (30855053518731922548121 : Int) * (280929681231058380099835733855413511356585929701717009733861874739167593104440131310358497852439521 : Int) = (906369361012203645119901107850869726892736486775770521195017356729658112935573949628070881 : Int) * 68619605953229816175771147965998822080838280311916230404394091045812643209 * 4094014783800073176130969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P04LogP3 * (q11EdgeS005G031082P04LogY ^ 2)) = N3.frac (906369361012203645119901107850869726892736486775770521195017356729658112935573949628070881) (280929681231058380099835733855413511356585929701717009733861874739167593104440131310358497852439521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (280929681231058380099835733855413511356585929701717009733861874739167593104440131310358497852439521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (280929681231058380099835733855413511356585929701717009733861874739167593104440131310358497852439521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (906369361012203645119901107850869726892736486775770521195017356729658112935573949628070881 : Int) * 280929681231058380099835733855413511356585929701717009733861874739167593104440131310358497852439521 = (906369361012203645119901107850869726892736486775770521195017356729658112935573949628070881 : Int) * 280929681231058380099835733855413511356585929701717009733861874739167593104440131310358497852439521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P04LogP3 * (q11EdgeS005G031082P04LogY ^ 2)) = q11EdgeS005G031082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P04LogY ^ 2) 3 q11EdgeS005G031082P04LogP3 q11EdgeS005G031082P04LogP4 q11EdgeS005G031082P04LogP3_exact hBridge19
theorem q11EdgeS005G031082P04LogP5_exact : (q11EdgeS005G031082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P04LogP5 := by
  have hBridge1 : q11EdgeS005G031082P04LogP5 = N3.frac (27966075141770398293540082853319597811547167553511049746206525236268711874176415715173728905071815097451121364601) (1150130268168194949196754057704757757719087979660313643795211574120344355199820904207128007298192136220415752019624847625849) := by simp only [q11EdgeS005G031082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P04LogP4 = N3.frac (906369361012203645119901107850869726892736486775770521195017356729658112935573949628070881) (280929681231058380099835733855413511356585929701717009733861874739167593104440131310358497852439521) := by simp only [q11EdgeS005G031082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P04LogY = N3.frac (-175656065989) (2023367189563) := by simp only [q11EdgeS005G031082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-175656065989 : Int) * (-175656065989 : Int) * (4094014783800073176130969 : Int) = (30855053518731922548121 : Int) * 2023367189563 * 2023367189563 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) = N3.frac (30855053518731922548121) (4094014783800073176130969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P04LogY ^ 2) = (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) := pow_two q11EdgeS005G031082P04LogY
  have hBridge10 : (q11EdgeS005G031082P04LogY ^ 2) = N3.frac (30855053518731922548121) (4094014783800073176130969) := hBridge9.trans hBridge8
  have hInt11 : (280929681231058380099835733855413511356585929701717009733861874739167593104440131310358497852439521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1150130268168194949196754057704757757719087979660313643795211574120344355199820904207128007298192136220415752019624847625849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (906369361012203645119901107850869726892736486775770521195017356729658112935573949628070881 : Int) * (30855053518731922548121 : Int) * (1150130268168194949196754057704757757719087979660313643795211574120344355199820904207128007298192136220415752019624847625849 : Int) = (27966075141770398293540082853319597811547167553511049746206525236268711874176415715173728905071815097451121364601 : Int) * 280929681231058380099835733855413511356585929701717009733861874739167593104440131310358497852439521 * 4094014783800073176130969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P04LogP4 * (q11EdgeS005G031082P04LogY ^ 2)) = N3.frac (27966075141770398293540082853319597811547167553511049746206525236268711874176415715173728905071815097451121364601) (1150130268168194949196754057704757757719087979660313643795211574120344355199820904207128007298192136220415752019624847625849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1150130268168194949196754057704757757719087979660313643795211574120344355199820904207128007298192136220415752019624847625849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1150130268168194949196754057704757757719087979660313643795211574120344355199820904207128007298192136220415752019624847625849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27966075141770398293540082853319597811547167553511049746206525236268711874176415715173728905071815097451121364601 : Int) * 1150130268168194949196754057704757757719087979660313643795211574120344355199820904207128007298192136220415752019624847625849 = (27966075141770398293540082853319597811547167553511049746206525236268711874176415715173728905071815097451121364601 : Int) * 1150130268168194949196754057704757757719087979660313643795211574120344355199820904207128007298192136220415752019624847625849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P04LogP4 * (q11EdgeS005G031082P04LogY ^ 2)) = q11EdgeS005G031082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P04LogY ^ 2) 4 q11EdgeS005G031082P04LogP4 q11EdgeS005G031082P04LogP5 q11EdgeS005G031082P04LogP4_exact hBridge19
theorem q11EdgeS005G031082P04LogP6_exact : (q11EdgeS005G031082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P04LogP6 := by
  have hBridge1 : q11EdgeS005G031082P04LogP6 = N3.frac (862894745208204077594063076359467262009174673558711066756708594796261769811082476226315221762146940689652169320502028397745586608464721) (4708650321176532829055135934141239301675961041719411030595154180816889246551308079905769161168484505501450944646335824941769555720554315795133817681) := by simp only [q11EdgeS005G031082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G031082P04LogP5 = N3.frac (27966075141770398293540082853319597811547167553511049746206525236268711874176415715173728905071815097451121364601) (1150130268168194949196754057704757757719087979660313643795211574120344355199820904207128007298192136220415752019624847625849) := by simp only [q11EdgeS005G031082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P04LogY = N3.frac (-175656065989) (2023367189563) := by simp only [q11EdgeS005G031082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-175656065989 : Int) * (-175656065989 : Int) * (4094014783800073176130969 : Int) = (30855053518731922548121 : Int) * 2023367189563 * 2023367189563 := by decide +kernel
  have hBridge8 : (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) = N3.frac (30855053518731922548121) (4094014783800073176130969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P04LogY ^ 2) = (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) := pow_two q11EdgeS005G031082P04LogY
  have hBridge10 : (q11EdgeS005G031082P04LogY ^ 2) = N3.frac (30855053518731922548121) (4094014783800073176130969) := hBridge9.trans hBridge8
  have hInt11 : (1150130268168194949196754057704757757719087979660313643795211574120344355199820904207128007298192136220415752019624847625849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4708650321176532829055135934141239301675961041719411030595154180816889246551308079905769161168484505501450944646335824941769555720554315795133817681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27966075141770398293540082853319597811547167553511049746206525236268711874176415715173728905071815097451121364601 : Int) * (30855053518731922548121 : Int) * (4708650321176532829055135934141239301675961041719411030595154180816889246551308079905769161168484505501450944646335824941769555720554315795133817681 : Int) = (862894745208204077594063076359467262009174673558711066756708594796261769811082476226315221762146940689652169320502028397745586608464721 : Int) * 1150130268168194949196754057704757757719087979660313643795211574120344355199820904207128007298192136220415752019624847625849 * 4094014783800073176130969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G031082P04LogP5 * (q11EdgeS005G031082P04LogY ^ 2)) = N3.frac (862894745208204077594063076359467262009174673558711066756708594796261769811082476226315221762146940689652169320502028397745586608464721) (4708650321176532829055135934141239301675961041719411030595154180816889246551308079905769161168484505501450944646335824941769555720554315795133817681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4708650321176532829055135934141239301675961041719411030595154180816889246551308079905769161168484505501450944646335824941769555720554315795133817681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4708650321176532829055135934141239301675961041719411030595154180816889246551308079905769161168484505501450944646335824941769555720554315795133817681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (862894745208204077594063076359467262009174673558711066756708594796261769811082476226315221762146940689652169320502028397745586608464721 : Int) * 4708650321176532829055135934141239301675961041719411030595154180816889246551308079905769161168484505501450944646335824941769555720554315795133817681 = (862894745208204077594063076359467262009174673558711066756708594796261769811082476226315221762146940689652169320502028397745586608464721 : Int) * 4708650321176532829055135934141239301675961041719411030595154180816889246551308079905769161168484505501450944646335824941769555720554315795133817681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G031082P04LogP5 * (q11EdgeS005G031082P04LogY ^ 2)) = q11EdgeS005G031082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P04LogY ^ 2) 5 q11EdgeS005G031082P04LogP5 q11EdgeS005G031082P04LogP6 q11EdgeS005G031082P04LogP5_exact hBridge19
def q11EdgeS005G031082P04LogPositive : QI := ⟨((-47846800015 : Rat) / 274877906944), ((-95693600029 : Rat) / 549755813888)⟩
theorem q11EdgeS005G031082P04LogPositive_exact : logPos q11EdgeS005G031082P04LogArgument q11EdgeS005G031082P04LogK = q11EdgeS005G031082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G031082P04LogArgument q11EdgeS005G031082P04LogK q11EdgeS005G031082P04LogDown q11EdgeS005G031082P04LogUp q11EdgeS005G031082P04LogY q11EdgeS005G031082P04LogH0 q11EdgeS005G031082P04LogP6 q11EdgeS005G031082P04LogPositive
    q11EdgeS005G031082P04LogDown_exact q11EdgeS005G031082P04LogUp_exact q11EdgeS005G031082P04LogY_exact q11EdgeS005G031082P04LogH0_exact q11EdgeS005G031082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P04LogDown = N3.frac (923855561787) (1099511627776) := by simp only [q11EdgeS005G031082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P04LogUp = N3.frac (230963890447) (274877906944) := by simp only [q11EdgeS005G031082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P04LogY = N3.frac (-175656065989) (2023367189563) := by simp only [q11EdgeS005G031082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G031082P04LogH0 = N3.frac (3995258552715881361842239161633694769500370054848459574668759001307041874244826490224426841422214707772987125660335693215493132) (3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785) := by simp only [q11EdgeS005G031082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P04LogP6 = N3.frac (862894745208204077594063076359467262009174673558711066756708594796261769811082476226315221762146940689652169320502028397745586608464721) (4708650321176532829055135934141239301675961041719411030595154180816889246551308079905769161168484505501450944646335824941769555720554315795133817681) := by simp only [q11EdgeS005G031082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (923855561787 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G031082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2023367189563 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-175656065989 : Int) * 1 < (0 : Int) * 2023367189563 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G031082P04LogY) = N3.frac (175656065989) (2023367189563) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-175656065989) (2023367189563))
  have hInt18 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8063525714480151766177384903438565386201531756244316978615718166402406711961230442804871144991991049298386424731414420647425647143485464955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-175656065989 : Int) * (3995258552715881361842239161633694769500370054848459574668759001307041874244826490224426841422214707772987125660335693215493132 : Int) * (8063525714480151766177384903438565386201531756244316978615718166402406711961230442804871144991991049298386424731414420647425647143485464955 : Int) = (-701791399978977491664055548783448325477241146914380564443014403950327484712735481508717184676563385319098177776639361727352721191768287548 : Int) * 2023367189563 * 3985201379202795498966752809946985630496639849522986775750408104326993190767379433077698545288235752003740580748000097023566785 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogH0) = N3.frac (-701791399978977491664055548783448325477241146914380564443014403950327484712735481508717184676563385319098177776639361727352721191768287548) (8063525714480151766177384903438565386201531756244316978615718166402406711961230442804871144991991049298386424731414420647425647143485464955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (8063525714480151766177384903438565386201531756244316978615718166402406711961230442804871144991991049298386424731414420647425647143485464955 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8063525714480151766177384903438565386201531756244316978615718166402406711961230442804871144991991049298386424731414420647425647143485464955 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-701791399978977491664055548783448325477241146914380564443014403950327484712735481508717184676563385319098177776639361727352721191768287548 : Int) * (8063525714480151766177384903438565386201531756244316978615718166402406711961230442804871144991991049298386424731414420647425647143485464955 : Int) = (-1403582799957954983328111097566896650954482293828761128886028807900654969425470963017434369353126770638196355553278723454705442383536575096 : Int) * 1 * 8063525714480151766177384903438565386201531756244316978615718166402406711961230442804871144991991049298386424731414420647425647143485464955 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogH0)) = N3.frac (-1403582799957954983328111097566896650954482293828761128886028807900654969425470963017434369353126770638196355553278723454705442383536575096) (8063525714480151766177384903438565386201531756244316978615718166402406711961230442804871144991991049298386424731414420647425647143485464955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4708650321176532829055135934141239301675961041719411030595154180816889246551308079905769161168484505501450944646335824941769555720554315795133817681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9527328566993878533913895903834290025729930008700882490198938522086138722318756819720309981503312487024382609887767999098311424086293115342890292352703808063403 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (175656065989 : Int) * (862894745208204077594063076359467262009174673558711066756708594796261769811082476226315221762146940689652169320502028397745586608464721 : Int) * (9527328566993878533913895903834290025729930008700882490198938522086138722318756819720309981503312487024382609887767999098311424086293115342890292352703808063403 : Int) = (151572696305853636998041620095626927260368739182056484608000989135975619448453431507531150292166851876096010623619105590842750700129993737954474069 : Int) * 2023367189563 * 4708650321176532829055135934141239301675961041719411030595154180816889246551308079905769161168484505501450944646335824941769555720554315795133817681 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G031082P04LogY) * q11EdgeS005G031082P04LogP6) = N3.frac (151572696305853636998041620095626927260368739182056484608000989135975619448453431507531150292166851876096010623619105590842750700129993737954474069) (9527328566993878533913895903834290025729930008700882490198938522086138722318756819720309981503312487024382609887767999098311424086293115342890292352703808063403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2023367189563 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-175656065989 : Int) * (-175656065989 : Int) * (4094014783800073176130969 : Int) = (30855053518731922548121 : Int) * 2023367189563 * 2023367189563 := by decide +kernel
  have hBridge37 : (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) = N3.frac (30855053518731922548121) (4094014783800073176130969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G031082P04LogY ^ 2) = (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogY) := pow_two q11EdgeS005G031082P04LogY
  have hBridge39 : (q11EdgeS005G031082P04LogY ^ 2) = N3.frac (30855053518731922548121) (4094014783800073176130969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4094014783800073176130969 - (30855053518731922548121 : Int) * 1) * (4094014783800073176130969 : Int) = (4063159730281341253582848 : Int) * 1 * 4094014783800073176130969 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G031082P04LogY ^ 2)) = N3.frac (4063159730281341253582848) (4094014783800073176130969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9527328566993878533913895903834290025729930008700882490198938522086138722318756819720309981503312487024382609887767999098311424086293115342890292352703808063403 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4094014783800073176130969 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (9455524665848148044279856379082641671513883961547998153507796332673046448457521086541100517063231090214480071814731297728569313157769381842042446532182829694976 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4063159730281341253582848 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (151572696305853636998041620095626927260368739182056484608000989135975619448453431507531150292166851876096010623619105590842750700129993737954474069 : Int) * 4094014783800073176130969 * (9455524665848148044279856379082641671513883961547998153507796332673046448457521086541100517063231090214480071814731297728569313157769381842042446532182829694976 : Int) = (151572696305853636998041620095626927260368739182056484608000989135975619448453431507531150292166851876096010623619105590842750700129993737954474069 : Int) * 9527328566993878533913895903834290025729930008700882490198938522086138722318756819720309981503312487024382609887767999098311424086293115342890292352703808063403 * (4063159730281341253582848 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G031082P04LogY) * q11EdgeS005G031082P04LogP6) / ((1 : Rat) - (q11EdgeS005G031082P04LogY ^ 2))) = N3.frac (151572696305853636998041620095626927260368739182056484608000989135975619448453431507531150292166851876096010623619105590842750700129993737954474069) (9455524665848148044279856379082641671513883961547998153507796332673046448457521086541100517063231090214480071814731297728569313157769381842042446532182829694976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (9455524665848148044279856379082641671513883961547998153507796332673046448457521086541100517063231090214480071814731297728569313157769381842042446532182829694976 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4727762332924074022139928189541320835756941980773999076753898166336523224228760543270550258531615545107240035907365648864284656578884690921021223266091414847488 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (151572696305853636998041620095626927260368739182056484608000989135975619448453431507531150292166851876096010623619105590842750700129993737954474069 : Int) * (4727762332924074022139928189541320835756941980773999076753898166336523224228760543270550258531615545107240035907365648864284656578884690921021223266091414847488 : Int) = (151572696305853636998041620095626927260368739182056484608000989135975619448453431507531150292166851876096010623619105590842750700129993737954474069 : Int) * 1 * 9455524665848148044279856379082641671513883961547998153507796332673046448457521086541100517063231090214480071814731297728569313157769381842042446532182829694976 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G031082P04LogY) * q11EdgeS005G031082P04LogP6) / ((1 : Rat) - (q11EdgeS005G031082P04LogY ^ 2)))) = N3.frac (151572696305853636998041620095626927260368739182056484608000989135975619448453431507531150292166851876096010623619105590842750700129993737954474069) (4727762332924074022139928189541320835756941980773999076753898166336523224228760543270550258531615545107240035907365648864284656578884690921021223266091414847488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G031082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G031082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G031082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G031082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((230963890447 : Int) * 1099511627776 - (923855561787 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G031082P04LogUp - q11EdgeS005G031082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (923855561787 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (923855561787 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (923855561787 : Int) = (1 : Int) * 1099511627776 * (923855561787 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082P04LogUp - q11EdgeS005G031082P04LogDown) / q11EdgeS005G031082P04LogDown) = N3.frac (1) (923855561787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8063525714480151766177384903438565386201531756244316978615718166402406711961230442804871144991991049298386424731414420647425647143485464955 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4727762332924074022139928189541320835756941980773999076753898166336523224228760543270550258531615545107240035907365648864284656578884690921021223266091414847488 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1403582799957954983328111097566896650954482293828761128886028807900654969425470963017434369353126770638196355553278723454705442383536575096 : Int) * 4727762332924074022139928189541320835756941980773999076753898166336523224228760543270550258531615545107240035907365648864284656578884690921021223266091414847488 - (151572696305853636998041620095626927260368739182056484608000989135975619448453431507531150292166851876096010623619105590842750700129993737954474069 : Int) * 8063525714480151766177384903438565386201531756244316978615718166402406711961230442804871144991991049298386424731414420647425647143485464955) * (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 : Int) = (-950496851817624087440749464070221819015480010997445393961533263792029360784416308584276006370676096847574936738045054717485287777145047081461938204633464252475263 : Int) * 8063525714480151766177384903438565386201531756244316978615718166402406711961230442804871144991991049298386424731414420647425647143485464955 * 4727762332924074022139928189541320835756941980773999076753898166336523224228760543270550258531615545107240035907365648864284656578884690921021223266091414847488 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082P04LogY) * q11EdgeS005G031082P04LogP6) / ((1 : Rat) - (q11EdgeS005G031082P04LogY ^ 2))))) = N3.frac (-950496851817624087440749464070221819015480010997445393961533263792029360784416308584276006370676096847574936738045054717485287777145047081461938204633464252475263) (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G031082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-950496851817624087440749464070221819015480010997445393961533263792029360784416308584276006370676096847574936738045054717485287777145047081461938204633464252475263 : Int) * 1 + (0 : Int) * 5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640) * (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 : Int) = (-950496851817624087440749464070221819015480010997445393961533263792029360784416308584276006370676096847574936738045054717485287777145047081461938204633464252475263 : Int) * 5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082P04LogY) * q11EdgeS005G031082P04LogP6) / ((1 : Rat) - (q11EdgeS005G031082P04LogY ^ 2))))) + ((q11EdgeS005G031082P04LogK : Rat) * L2.lo)) = N3.frac (-950496851817624087440749464070221819015480010997445393961533263792029360784416308584276006370676096847574936738045054717485287777145047081461938204633464252475263) (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8063525714480151766177384903438565386201531756244316978615718166402406711961230442804871144991991049298386424731414420647425647143485464955 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4727762332924074022139928189541320835756941980773999076753898166336523224228760543270550258531615545107240035907365648864284656578884690921021223266091414847488 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1403582799957954983328111097566896650954482293828761128886028807900654969425470963017434369353126770638196355553278723454705442383536575096 : Int) * 4727762332924074022139928189541320835756941980773999076753898166336523224228760543270550258531615545107240035907365648864284656578884690921021223266091414847488 + (151572696305853636998041620095626927260368739182056484608000989135975619448453431507531150292166851876096010623619105590842750700129993737954474069 : Int) * 8063525714480151766177384903438565386201531756244316978615718166402406711961230442804871144991991049298386424731414420647425647143485464955) * (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 : Int) = (-950496851817273954512282942168756342873059112795473942174022713312584878499512204903350078943893699890400031310211272932944727643230200327344637919098789417375873 : Int) * 8063525714480151766177384903438565386201531756244316978615718166402406711961230442804871144991991049298386424731414420647425647143485464955 * 4727762332924074022139928189541320835756941980773999076753898166336523224228760543270550258531615545107240035907365648864284656578884690921021223266091414847488 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P04LogY) * q11EdgeS005G031082P04LogP6) / ((1 : Rat) - (q11EdgeS005G031082P04LogY ^ 2))))) = N3.frac (-950496851817273954512282942168756342873059112795473942174022713312584878499512204903350078943893699890400031310211272932944727643230200327344637919098789417375873) (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (923855561787 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-950496851817273954512282942168756342873059112795473942174022713312584878499512204903350078943893699890400031310211272932944727643230200327344637919098789417375873 : Int) * 923855561787 + (1 : Int) * 5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640) * (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 : Int) = (-950496851811363327656321805447374197662166695723876171326760883303580156856631962078208425308178880463885313317479745519220262061064273022628195313627543915649153 : Int) * 5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 * 923855561787 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P04LogY) * q11EdgeS005G031082P04LogP6) / ((1 : Rat) - (q11EdgeS005G031082P04LogY ^ 2))))) + ((q11EdgeS005G031082P04LogUp - q11EdgeS005G031082P04LogDown) / q11EdgeS005G031082P04LogDown)) = N3.frac (-950496851811363327656321805447374197662166695723876171326760883303580156856631962078208425308178880463885313317479745519220262061064273022628195313627543915649153) (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G031082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-950496851811363327656321805447374197662166695723876171326760883303580156856631962078208425308178880463885313317479745519220262061064273022628195313627543915649153 : Int) * 1 + (0 : Int) * 5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640) * (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 : Int) = (-950496851811363327656321805447374197662166695723876171326760883303580156856631962078208425308178880463885313317479745519220262061064273022628195313627543915649153 : Int) * 5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P04LogY) * q11EdgeS005G031082P04LogP6) / ((1 : Rat) - (q11EdgeS005G031082P04LogY ^ 2))))) + ((q11EdgeS005G031082P04LogUp - q11EdgeS005G031082P04LogDown) / q11EdgeS005G031082P04LogDown)) + ((q11EdgeS005G031082P04LogK : Rat) * L2.hi)) = N3.frac (-950496851811363327656321805447374197662166695723876171326760883303580156856631962078208425308178880463885313317479745519220262061064273022628195313627543915649153) (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 : Nat) := by decide +kernel
  have hInt114 : (-191387200060 : Int) * 5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 ≤ (-950496851817624087440749464070221819015480010997445393961533263792029360784416308584276006370676096847574936738045054717485287777145047081461938204633464252475263 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-950496851817624087440749464070221819015480010997445393961533263792029360784416308584276006370676096847574936738045054717485287777145047081461938204633464252475263 : Int) * 1099511627776 < ((-191387200060 : Int)+1) * 5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082P04LogY) * q11EdgeS005G031082P04LogP6) / ((1 : Rat) - (q11EdgeS005G031082P04LogY ^ 2))))) + ((q11EdgeS005G031082P04LogK : Rat) * L2.lo))) = N3.frac (-191387200060) 1099511627776 := root129_rdn_cert (-191387200060 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 : Nat) := by decide +kernel
  have hInt118 : ((-191387200058 : Int)-1) * 5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 < (-950496851811363327656321805447374197662166695723876171326760883303580156856631962078208425308178880463885313317479745519220262061064273022628195313627543915649153 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-950496851811363327656321805447374197662166695723876171326760883303580156856631962078208425308178880463885313317479745519220262061064273022628195313627543915649153 : Int) * 1099511627776 ≤ (-191387200058 : Int) * 5460565494527305495571617058920225565299267987793968933650752382118684323984218427477485548604015954598862241473007324438248778348611818013779512872335584148848640 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P04LogY) * q11EdgeS005G031082P04LogP6) / ((1 : Rat) - (q11EdgeS005G031082P04LogY ^ 2))))) + ((q11EdgeS005G031082P04LogUp - q11EdgeS005G031082P04LogDown) / q11EdgeS005G031082P04LogDown)) + ((q11EdgeS005G031082P04LogK : Rat) * L2.hi))) = N3.frac (-191387200058) 1099511627776 := root129_rup_cert (-191387200058 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G031082P04LogPositive.lo = N3.frac (-47846800015) (274877906944) := by simp only [q11EdgeS005G031082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G031082P04LogPositive.hi = N3.frac (-95693600029) (549755813888) := by simp only [q11EdgeS005G031082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-191387200060 : Int) * 274877906944 = (-47846800015 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G031082P04LogY) * q11EdgeS005G031082P04LogP6) / ((1 : Rat) - (q11EdgeS005G031082P04LogY ^ 2))))) + ((q11EdgeS005G031082P04LogK : Rat) * L2.lo))) = q11EdgeS005G031082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-191387200058 : Int) * 549755813888 = (-95693600029 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G031082P04LogY * q11EdgeS005G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G031082P04LogY) * q11EdgeS005G031082P04LogP6) / ((1 : Rat) - (q11EdgeS005G031082P04LogY ^ 2))))) + ((q11EdgeS005G031082P04LogUp - q11EdgeS005G031082P04LogDown) / q11EdgeS005G031082P04LogDown)) + ((q11EdgeS005G031082P04LogK : Rat) * L2.hi))) = q11EdgeS005G031082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G031082P04LogValue : QI := ⟨((-47846800015 : Rat) / 274877906944), ((-95693600029 : Rat) / 549755813888)⟩
theorem q11EdgeS005G031082P04LogValue_exact : logI q11EdgeS005G031082P04LogArgument = q11EdgeS005G031082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G031082P04LogArgument q11EdgeS005G031082P04LogK q11EdgeS005G031082P04LogPositive q11EdgeS005G031082P04LogValue q11EdgeS005G031082P04LogK_exact q11EdgeS005G031082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P04LogArgument = N3.frac (174200144730744623743441219475716178531321) (207321460858047141582429878684808025000000) := by simp only [q11EdgeS005G031082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (207321460858047141582429878684808025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 207321460858047141582429878684808025000000 < (174200144730744623743441219475716178531321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G031082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P04LogPositive.lo = N3.frac (-47846800015) (274877906944) := by simp only [q11EdgeS005G031082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G031082P04LogPositive.hi = N3.frac (-95693600029) (549755813888) := by simp only [q11EdgeS005G031082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G031082P04LogValue.lo = N3.frac (-47846800015) (274877906944) := by simp only [q11EdgeS005G031082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G031082P04LogValue.hi = N3.frac (-95693600029) (549755813888) := by simp only [q11EdgeS005G031082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-47846800015 : Int) * 274877906944 = (-47846800015 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G031082P04LogPositive.lo = q11EdgeS005G031082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-95693600029 : Int) * 549755813888 = (-95693600029 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G031082P04LogPositive.hi = q11EdgeS005G031082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G031082P04AtanMagnitude : Rat := ((359950569537367710389 : Rat) / 211271702365625000000)
def q11EdgeS005G031082P04AtanReduced : Rat := ((211271702365625000000 : Rat) / 359950569537367710389)
def q11EdgeS005G031082P04AtanRatio : Rat := ((62592835193882289611 : Rat) / 931172841440360420778)
def q11EdgeS005G031082P04AtanDown : Rat := ((36954229681 : Rat) / 549755813888)
def q11EdgeS005G031082P04AtanUp : Rat := ((73908459363 : Rat) / 1099511627776)
def q11EdgeS005G031082P04AtanIndex : Nat := 2
theorem q11EdgeS005G031082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G031082P04AtanArgument = q11EdgeS005G031082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G031082P04AtanArgument = N3.frac (-359950569537367710389) (211271702365625000000) := by simp only [q11EdgeS005G031082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-359950569537367710389 : Int) * 1 < (0 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G031082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G031082P04AtanArgument) = N3.frac (359950569537367710389) (211271702365625000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-359950569537367710389) (211271702365625000000))
  have hBridge8 : q11EdgeS005G031082P04AtanMagnitude = N3.frac (359950569537367710389) (211271702365625000000) := by simp only [q11EdgeS005G031082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (359950569537367710389 : Int) * 211271702365625000000 = (359950569537367710389 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G031082P04AtanArgument) = q11EdgeS005G031082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G031082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G031082P04AtanMagnitude = q11EdgeS005G031082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G031082P04AtanMagnitude = N3.frac (359950569537367710389) (211271702365625000000) := by simp only [q11EdgeS005G031082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 211271702365625000000 < (359950569537367710389 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G031082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (211271702365625000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (359950569537367710389 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (359950569537367710389 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 211271702365625000000 * (359950569537367710389 : Int) = (211271702365625000000 : Int) * 1 * (359950569537367710389 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G031082P04AtanMagnitude) = N3.frac (211271702365625000000) (359950569537367710389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G031082P04AtanReduced = N3.frac (211271702365625000000) (359950569537367710389) := by simp only [q11EdgeS005G031082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (359950569537367710389 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (359950569537367710389 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (211271702365625000000 : Int) * 359950569537367710389 = (211271702365625000000 : Int) * 359950569537367710389 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G031082P04AtanMagnitude) = q11EdgeS005G031082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G031082P04AtanIndex_exact : atIdx q11EdgeS005G031082P04AtanReduced = q11EdgeS005G031082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G031082P04AtanReduced = N3.frac (211271702365625000000) (359950569537367710389) := by simp only [q11EdgeS005G031082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (359950569537367710389 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 359950569537367710389 ≤ (211271702365625000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (359950569537367710389 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 359950569537367710389 ≤ (211271702365625000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G031082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (359950569537367710389 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (211271702365625000000 : Int) * 8 < (5 : Int) * 359950569537367710389 := by decide +kernel
  have hBridge37 : q11EdgeS005G031082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G031082P04AtanIndex]
theorem q11EdgeS005G031082P04AtanRatio_exact : (q11EdgeS005G031082P04AtanReduced - (q11EdgeS005G031082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G031082P04AtanReduced * ((q11EdgeS005G031082P04AtanIndex : Rat) / 4)) = q11EdgeS005G031082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G031082P04AtanReduced = N3.frac (211271702365625000000) (359950569537367710389) := by simp only [q11EdgeS005G031082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G031082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G031082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G031082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G031082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (359950569537367710389 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (719901139074735420778 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((211271702365625000000 : Int) * 2 - (1 : Int) * 359950569537367710389) * (719901139074735420778 : Int) = (62592835193882289611 : Int) * 359950569537367710389 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G031082P04AtanReduced - ((q11EdgeS005G031082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (62592835193882289611) (719901139074735420778) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (359950569537367710389 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (359950569537367710389 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (211271702365625000000 : Int) * (1 : Int) * (359950569537367710389 : Int) = (105635851182812500000 : Int) * 359950569537367710389 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G031082P04AtanReduced * ((q11EdgeS005G031082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (105635851182812500000) (359950569537367710389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (359950569537367710389 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (359950569537367710389 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 359950569537367710389 + (105635851182812500000 : Int) * 1) * (359950569537367710389 : Int) = (465586420720180210389 : Int) * 1 * 359950569537367710389 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G031082P04AtanReduced * ((q11EdgeS005G031082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (465586420720180210389) (359950569537367710389) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (719901139074735420778 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (359950569537367710389 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (931172841440360420778 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (465586420720180210389 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (62592835193882289611 : Int) * 359950569537367710389 * (931172841440360420778 : Int) = (62592835193882289611 : Int) * 719901139074735420778 * (465586420720180210389 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G031082P04AtanReduced - ((q11EdgeS005G031082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P04AtanReduced * ((q11EdgeS005G031082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (62592835193882289611) (931172841440360420778) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G031082P04AtanRatio = N3.frac (62592835193882289611) (931172841440360420778) := by simp only [q11EdgeS005G031082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (931172841440360420778 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (931172841440360420778 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (62592835193882289611 : Int) * 931172841440360420778 = (62592835193882289611 : Int) * 931172841440360420778 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G031082P04AtanReduced - ((q11EdgeS005G031082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G031082P04AtanReduced * ((q11EdgeS005G031082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G031082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G031082P04AtanDown_exact : rdn q11EdgeS005G031082P04AtanRatio = q11EdgeS005G031082P04AtanDown := by
  have hBridge1 : q11EdgeS005G031082P04AtanRatio = N3.frac (62592835193882289611) (931172841440360420778) := by simp only [q11EdgeS005G031082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (931172841440360420778 : Nat) := by decide +kernel
  have hInt3 : (73908459362 : Int) * 931172841440360420778 ≤ (62592835193882289611 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (62592835193882289611 : Int) * 1099511627776 < ((73908459362 : Int)+1) * 931172841440360420778 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G031082P04AtanRatio) = N3.frac (73908459362) 1099511627776 := root129_rdn_cert (73908459362 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P04AtanDown = N3.frac (36954229681) (549755813888) := by simp only [q11EdgeS005G031082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (73908459362 : Int) * 549755813888 = (36954229681 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G031082P04AtanRatio) = q11EdgeS005G031082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G031082P04AtanUp_exact : rup q11EdgeS005G031082P04AtanRatio = q11EdgeS005G031082P04AtanUp := by
  have hBridge1 : q11EdgeS005G031082P04AtanRatio = N3.frac (62592835193882289611) (931172841440360420778) := by simp only [q11EdgeS005G031082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (931172841440360420778 : Nat) := by decide +kernel
  have hInt3 : ((73908459363 : Int)-1) * 931172841440360420778 < (62592835193882289611 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (62592835193882289611 : Int) * 1099511627776 ≤ (73908459363 : Int) * 931172841440360420778 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G031082P04AtanRatio) = N3.frac (73908459363) 1099511627776 := root129_rup_cert (73908459363 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G031082P04AtanUp = N3.frac (73908459363) (1099511627776) := by simp only [q11EdgeS005G031082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (73908459363 : Int) * 1099511627776 = (73908459363 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G031082P04AtanRatio) = q11EdgeS005G031082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G031082P04AtanH0 : Rat := ((8724664062613531011462926016907846313224501158934537542290229508154646026049167584629222428155919750095666213569037363237 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G031082P04AtanH1 : Rat := ((9610930329028320973115233135970348123026566766370028843181467679562076943176998948478628772045243 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G031082P04AtanH2 : Rat := ((19070110500810564630903187080910071569334621351243548970289650789530863717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G031082P04AtanH3 : Rat := ((9011378518610064592582017362675184163257296923519 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G031082P04AtanH4 : Rat := ((3312255468118385318186135 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G031082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G031082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G031082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G031082P04AtanP1 : Rat := ((1365615091316101361761 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G031082P04AtanP2 : Rat := ((1864904577630283860912863941409158593021121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G031082P04AtanP3 : Rat := ((2546741835076395535619607301245623792683918867868202139134754081 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G031082P04AtanP4 : Rat := ((3477869083666387443448520470351625797813614831389740143420081978838745326285952096641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G031082P04AtanP5 : Rat := ((4749430506276519455599634949432106964458020360196431347091211570218348630466998147543703735563633173944801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G031082P04AtanP6 : Rat := ((6485893974528286638145209398569962134920050624950094635109573144032062678486294121953993891127200001200455337744517180346154561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G031082P04AtanH6_exact : hsum (-q11EdgeS005G031082P04AtanDown ^ 2) 6 0 = q11EdgeS005G031082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G031082P04AtanDown = N3.frac (36954229681) (549755813888) := by simp only [q11EdgeS005G031082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36954229681 : Int) * (36954229681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1365615091316101361761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P04AtanDown ^ 2) = (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) := pow_two q11EdgeS005G031082P04AtanDown
  have hBridge8 : (q11EdgeS005G031082P04AtanDown ^ 2) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P04AtanDown ^ 2)) = N3.frac (-1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G031082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G031082P04AtanH5_exact : hsum (-q11EdgeS005G031082P04AtanDown ^ 2) 5 1 = q11EdgeS005G031082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G031082P04AtanDown = N3.frac (36954229681) (549755813888) := by simp only [q11EdgeS005G031082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36954229681 : Int) * (36954229681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1365615091316101361761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P04AtanDown ^ 2) = (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) := pow_two q11EdgeS005G031082P04AtanDown
  have hBridge8 : (q11EdgeS005G031082P04AtanDown ^ 2) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P04AtanDown ^ 2)) = N3.frac (-1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G031082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1365615091316101361761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH6)) = q11EdgeS005G031082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P04AtanDown ^ 2) 5 0 q11EdgeS005G031082P04AtanH6 q11EdgeS005G031082P04AtanH5 q11EdgeS005G031082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_905af8ae6b532423 : q11EdgeS005G031082P04AtanH4 = N3.frac (3312255468118385318186135) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P04AtanH4_exact : hsum (-q11EdgeS005G031082P04AtanDown ^ 2) 4 2 = q11EdgeS005G031082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G031082P04AtanDown = N3.frac (36954229681) (549755813888) := by simp only [q11EdgeS005G031082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36954229681 : Int) * (36954229681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1365615091316101361761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P04AtanDown ^ 2) = (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) := pow_two q11EdgeS005G031082P04AtanDown
  have hBridge8 : (q11EdgeS005G031082P04AtanDown ^ 2) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P04AtanDown ^ 2)) = N3.frac (-1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P04AtanH4 = N3.frac (3312255468118385318186135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_905af8ae6b532423
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G031082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1365615091316101361761 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1365615091316101361761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH5) = N3.frac (-1365615091316101361761) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1365615091316101361761 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3312255468118385318186135 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH5)) = N3.frac (3312255468118385318186135) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3312255468118385318186135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3312255468118385318186135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH5)) = q11EdgeS005G031082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P04AtanDown ^ 2) 4 1 q11EdgeS005G031082P04AtanH5 q11EdgeS005G031082P04AtanH4 q11EdgeS005G031082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0dc0585359bd6a8f : q11EdgeS005G031082P04AtanH3 = N3.frac (9011378518610064592582017362675184163257296923519) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P04AtanH3_exact : hsum (-q11EdgeS005G031082P04AtanDown ^ 2) 3 3 = q11EdgeS005G031082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G031082P04AtanDown = N3.frac (36954229681) (549755813888) := by simp only [q11EdgeS005G031082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36954229681 : Int) * (36954229681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1365615091316101361761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P04AtanDown ^ 2) = (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) := pow_two q11EdgeS005G031082P04AtanDown
  have hBridge8 : (q11EdgeS005G031082P04AtanDown ^ 2) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P04AtanDown ^ 2)) = N3.frac (-1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P04AtanH3 = N3.frac (9011378518610064592582017362675184163257296923519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0dc0585359bd6a8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P04AtanH4 = N3.frac (3312255468118385318186135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_905af8ae6b532423
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1365615091316101361761 : Int) * (3312255468118385318186135 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4523266053556744829040362822402431551969383735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH4) = N3.frac (-4523266053556744829040362822402431551969383735) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4523266053556744829040362822402431551969383735 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9011378518610064592582017362675184163257296923519 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH4)) = N3.frac (9011378518610064592582017362675184163257296923519) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9011378518610064592582017362675184163257296923519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9011378518610064592582017362675184163257296923519 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH4)) = q11EdgeS005G031082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P04AtanDown ^ 2) 3 2 q11EdgeS005G031082P04AtanH4 q11EdgeS005G031082P04AtanH3 q11EdgeS005G031082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5486098310d201a2 : q11EdgeS005G031082P04AtanH2 = N3.frac (19070110500810564630903187080910071569334621351243548970289650789530863717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P04AtanH2_exact : hsum (-q11EdgeS005G031082P04AtanDown ^ 2) 2 4 = q11EdgeS005G031082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G031082P04AtanDown = N3.frac (36954229681) (549755813888) := by simp only [q11EdgeS005G031082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36954229681 : Int) * (36954229681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1365615091316101361761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P04AtanDown ^ 2) = (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) := pow_two q11EdgeS005G031082P04AtanDown
  have hBridge8 : (q11EdgeS005G031082P04AtanDown ^ 2) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P04AtanDown ^ 2)) = N3.frac (-1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P04AtanH2 = N3.frac (19070110500810564630903187080910071569334621351243548970289650789530863717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5486098310d201a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P04AtanH3 = N3.frac (9011378518610064592582017362675184163257296923519) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0dc0585359bd6a8f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1365615091316101361761 : Int) * (9011378518610064592582017362675184163257296923519 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-12306074498575637573191233864368596971970543922552512124173271768156959 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH3) = N3.frac (-12306074498575637573191233864368596971970543922552512124173271768156959) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-12306074498575637573191233864368596971970543922552512124173271768156959 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19070110500810564630903187080910071569334621351243548970289650789530863717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH3)) = N3.frac (19070110500810564630903187080910071569334621351243548970289650789530863717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19070110500810564630903187080910071569334621351243548970289650789530863717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19070110500810564630903187080910071569334621351243548970289650789530863717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH3)) = q11EdgeS005G031082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P04AtanDown ^ 2) 2 3 q11EdgeS005G031082P04AtanH3 q11EdgeS005G031082P04AtanH2 q11EdgeS005G031082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_231d53dbd2ca260b : q11EdgeS005G031082P04AtanH1 = N3.frac (9610930329028320973115233135970348123026566766370028843181467679562076943176998948478628772045243) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P04AtanH1_exact : hsum (-q11EdgeS005G031082P04AtanDown ^ 2) 1 5 = q11EdgeS005G031082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G031082P04AtanDown = N3.frac (36954229681) (549755813888) := by simp only [q11EdgeS005G031082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36954229681 : Int) * (36954229681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1365615091316101361761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P04AtanDown ^ 2) = (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) := pow_two q11EdgeS005G031082P04AtanDown
  have hBridge8 : (q11EdgeS005G031082P04AtanDown ^ 2) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P04AtanDown ^ 2)) = N3.frac (-1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P04AtanH1 = N3.frac (9610930329028320973115233135970348123026566766370028843181467679562076943176998948478628772045243) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_231d53dbd2ca260b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P04AtanH2 = N3.frac (19070110500810564630903187080910071569334621351243548970289650789530863717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5486098310d201a2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1365615091316101361761 : Int) * (19070110500810564630903187080910071569334621351243548970289650789530863717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-26042430692972562690431202411810831528604027856275646228036449479578460247375408070282206125637 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH2) = N3.frac (-26042430692972562690431202411810831528604027856275646228036449479578460247375408070282206125637) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-26042430692972562690431202411810831528604027856275646228036449479578460247375408070282206125637 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9610930329028320973115233135970348123026566766370028843181467679562076943176998948478628772045243 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH2)) = N3.frac (9610930329028320973115233135970348123026566766370028843181467679562076943176998948478628772045243) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9610930329028320973115233135970348123026566766370028843181467679562076943176998948478628772045243 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9610930329028320973115233135970348123026566766370028843181467679562076943176998948478628772045243 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH2)) = q11EdgeS005G031082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P04AtanDown ^ 2) 1 4 q11EdgeS005G031082P04AtanH2 q11EdgeS005G031082P04AtanH1 q11EdgeS005G031082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_211c139524d40a39 : q11EdgeS005G031082P04AtanH0 = N3.frac (8724664062613531011462926016907846313224501158934537542290229508154646026049167584629222428155919750095666213569037363237) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P04AtanH0_exact : hsum (-q11EdgeS005G031082P04AtanDown ^ 2) 0 6 = q11EdgeS005G031082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G031082P04AtanDown = N3.frac (36954229681) (549755813888) := by simp only [q11EdgeS005G031082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36954229681 : Int) * (36954229681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1365615091316101361761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G031082P04AtanDown ^ 2) = (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) := pow_two q11EdgeS005G031082P04AtanDown
  have hBridge8 : (q11EdgeS005G031082P04AtanDown ^ 2) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G031082P04AtanDown ^ 2)) = N3.frac (-1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G031082P04AtanH0 = N3.frac (8724664062613531011462926016907846313224501158934537542290229508154646026049167584629222428155919750095666213569037363237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_211c139524d40a39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G031082P04AtanH1 = N3.frac (9610930329028320973115233135970348123026566766370028843181467679562076943176998948478628772045243) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_231d53dbd2ca260b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1365615091316101361761 : Int) * (9610930329028320973115233135970348123026566766370028843181467679562076943176998948478628772045243 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-13124831498908698652073915700001484189981821683879910793984037170885233998053840558005256527359142409611609561402152923 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH1) = N3.frac (-13124831498908698652073915700001484189981821683879910793984037170885233998053840558005256527359142409611609561402152923) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-13124831498908698652073915700001484189981821683879910793984037170885233998053840558005256527359142409611609561402152923 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8724664062613531011462926016907846313224501158934537542290229508154646026049167584629222428155919750095666213569037363237 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH1)) = N3.frac (8724664062613531011462926016907846313224501158934537542290229508154646026049167584629222428155919750095666213569037363237) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8724664062613531011462926016907846313224501158934537542290229508154646026049167584629222428155919750095666213569037363237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8724664062613531011462926016907846313224501158934537542290229508154646026049167584629222428155919750095666213569037363237 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G031082P04AtanDown ^ 2)) * q11EdgeS005G031082P04AtanH1)) = q11EdgeS005G031082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G031082P04AtanDown ^ 2) 0 5 q11EdgeS005G031082P04AtanH1 q11EdgeS005G031082P04AtanH0 q11EdgeS005G031082P04AtanH1_exact hBridge33
theorem q11EdgeS005G031082P04AtanP0_exact : (q11EdgeS005G031082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G031082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G031082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G031082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4d1f7b1f5ac45438 : q11EdgeS005G031082P04AtanP1 = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P04AtanP1_exact : (q11EdgeS005G031082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G031082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G031082P04AtanP1 = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4d1f7b1f5ac45438
  have hBridge2 : q11EdgeS005G031082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G031082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G031082P04AtanDown = N3.frac (36954229681) (549755813888) := by simp only [q11EdgeS005G031082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36954229681 : Int) * (36954229681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1365615091316101361761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P04AtanDown ^ 2) = (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) := pow_two q11EdgeS005G031082P04AtanDown
  have hBridge10 : (q11EdgeS005G031082P04AtanDown ^ 2) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1365615091316101361761 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1365615091316101361761 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P04AtanP0 * (q11EdgeS005G031082P04AtanDown ^ 2)) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1365615091316101361761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1365615091316101361761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P04AtanP0 * (q11EdgeS005G031082P04AtanDown ^ 2)) = q11EdgeS005G031082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P04AtanDown ^ 2) 0 q11EdgeS005G031082P04AtanP0 q11EdgeS005G031082P04AtanP1 q11EdgeS005G031082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9d7a27226d6bb7b2 : q11EdgeS005G031082P04AtanP2 = N3.frac (1864904577630283860912863941409158593021121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P04AtanP2_exact : (q11EdgeS005G031082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G031082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G031082P04AtanP2 = N3.frac (1864904577630283860912863941409158593021121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9d7a27226d6bb7b2
  have hBridge2 : q11EdgeS005G031082P04AtanP1 = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4d1f7b1f5ac45438
  have hBridge3 : q11EdgeS005G031082P04AtanDown = N3.frac (36954229681) (549755813888) := by simp only [q11EdgeS005G031082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36954229681 : Int) * (36954229681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1365615091316101361761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P04AtanDown ^ 2) = (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) := pow_two q11EdgeS005G031082P04AtanDown
  have hBridge10 : (q11EdgeS005G031082P04AtanDown ^ 2) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1365615091316101361761 : Int) * (1365615091316101361761 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1864904577630283860912863941409158593021121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P04AtanP1 * (q11EdgeS005G031082P04AtanDown ^ 2)) = N3.frac (1864904577630283860912863941409158593021121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1864904577630283860912863941409158593021121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1864904577630283860912863941409158593021121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P04AtanP1 * (q11EdgeS005G031082P04AtanDown ^ 2)) = q11EdgeS005G031082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P04AtanDown ^ 2) 1 q11EdgeS005G031082P04AtanP1 q11EdgeS005G031082P04AtanP2 q11EdgeS005G031082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e78c30932af05b2a : q11EdgeS005G031082P04AtanP3 = N3.frac (2546741835076395535619607301245623792683918867868202139134754081) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P04AtanP3_exact : (q11EdgeS005G031082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G031082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G031082P04AtanP3 = N3.frac (2546741835076395535619607301245623792683918867868202139134754081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e78c30932af05b2a
  have hBridge2 : q11EdgeS005G031082P04AtanP2 = N3.frac (1864904577630283860912863941409158593021121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9d7a27226d6bb7b2
  have hBridge3 : q11EdgeS005G031082P04AtanDown = N3.frac (36954229681) (549755813888) := by simp only [q11EdgeS005G031082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36954229681 : Int) * (36954229681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1365615091316101361761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P04AtanDown ^ 2) = (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) := pow_two q11EdgeS005G031082P04AtanDown
  have hBridge10 : (q11EdgeS005G031082P04AtanDown ^ 2) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1864904577630283860912863941409158593021121 : Int) * (1365615091316101361761 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2546741835076395535619607301245623792683918867868202139134754081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P04AtanP2 * (q11EdgeS005G031082P04AtanDown ^ 2)) = N3.frac (2546741835076395535619607301245623792683918867868202139134754081) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2546741835076395535619607301245623792683918867868202139134754081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2546741835076395535619607301245623792683918867868202139134754081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P04AtanP2 * (q11EdgeS005G031082P04AtanDown ^ 2)) = q11EdgeS005G031082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P04AtanDown ^ 2) 2 q11EdgeS005G031082P04AtanP2 q11EdgeS005G031082P04AtanP3 q11EdgeS005G031082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4db9bec47aa05f12 : q11EdgeS005G031082P04AtanP4 = N3.frac (3477869083666387443448520470351625797813614831389740143420081978838745326285952096641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P04AtanP4_exact : (q11EdgeS005G031082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G031082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G031082P04AtanP4 = N3.frac (3477869083666387443448520470351625797813614831389740143420081978838745326285952096641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4db9bec47aa05f12
  have hBridge2 : q11EdgeS005G031082P04AtanP3 = N3.frac (2546741835076395535619607301245623792683918867868202139134754081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e78c30932af05b2a
  have hBridge3 : q11EdgeS005G031082P04AtanDown = N3.frac (36954229681) (549755813888) := by simp only [q11EdgeS005G031082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36954229681 : Int) * (36954229681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1365615091316101361761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P04AtanDown ^ 2) = (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) := pow_two q11EdgeS005G031082P04AtanDown
  have hBridge10 : (q11EdgeS005G031082P04AtanDown ^ 2) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2546741835076395535619607301245623792683918867868202139134754081 : Int) * (1365615091316101361761 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3477869083666387443448520470351625797813614831389740143420081978838745326285952096641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P04AtanP3 * (q11EdgeS005G031082P04AtanDown ^ 2)) = N3.frac (3477869083666387443448520470351625797813614831389740143420081978838745326285952096641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3477869083666387443448520470351625797813614831389740143420081978838745326285952096641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3477869083666387443448520470351625797813614831389740143420081978838745326285952096641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P04AtanP3 * (q11EdgeS005G031082P04AtanDown ^ 2)) = q11EdgeS005G031082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P04AtanDown ^ 2) 3 q11EdgeS005G031082P04AtanP3 q11EdgeS005G031082P04AtanP4 q11EdgeS005G031082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8b09cebabe485269 : q11EdgeS005G031082P04AtanP5 = N3.frac (4749430506276519455599634949432106964458020360196431347091211570218348630466998147543703735563633173944801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P04AtanP5_exact : (q11EdgeS005G031082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G031082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G031082P04AtanP5 = N3.frac (4749430506276519455599634949432106964458020360196431347091211570218348630466998147543703735563633173944801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b09cebabe485269
  have hBridge2 : q11EdgeS005G031082P04AtanP4 = N3.frac (3477869083666387443448520470351625797813614831389740143420081978838745326285952096641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4db9bec47aa05f12
  have hBridge3 : q11EdgeS005G031082P04AtanDown = N3.frac (36954229681) (549755813888) := by simp only [q11EdgeS005G031082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36954229681 : Int) * (36954229681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1365615091316101361761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P04AtanDown ^ 2) = (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) := pow_two q11EdgeS005G031082P04AtanDown
  have hBridge10 : (q11EdgeS005G031082P04AtanDown ^ 2) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3477869083666387443448520470351625797813614831389740143420081978838745326285952096641 : Int) * (1365615091316101361761 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4749430506276519455599634949432106964458020360196431347091211570218348630466998147543703735563633173944801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P04AtanP4 * (q11EdgeS005G031082P04AtanDown ^ 2)) = N3.frac (4749430506276519455599634949432106964458020360196431347091211570218348630466998147543703735563633173944801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4749430506276519455599634949432106964458020360196431347091211570218348630466998147543703735563633173944801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4749430506276519455599634949432106964458020360196431347091211570218348630466998147543703735563633173944801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P04AtanP4 * (q11EdgeS005G031082P04AtanDown ^ 2)) = q11EdgeS005G031082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P04AtanDown ^ 2) 4 q11EdgeS005G031082P04AtanP4 q11EdgeS005G031082P04AtanP5 q11EdgeS005G031082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_deda0e01e62edd64 : q11EdgeS005G031082P04AtanP6 = N3.frac (6485893974528286638145209398569962134920050624950094635109573144032062678486294121953993891127200001200455337744517180346154561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P04AtanP6_exact : (q11EdgeS005G031082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G031082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G031082P04AtanP6 = N3.frac (6485893974528286638145209398569962134920050624950094635109573144032062678486294121953993891127200001200455337744517180346154561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_deda0e01e62edd64
  have hBridge2 : q11EdgeS005G031082P04AtanP5 = N3.frac (4749430506276519455599634949432106964458020360196431347091211570218348630466998147543703735563633173944801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b09cebabe485269
  have hBridge3 : q11EdgeS005G031082P04AtanDown = N3.frac (36954229681) (549755813888) := by simp only [q11EdgeS005G031082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36954229681 : Int) * (36954229681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1365615091316101361761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G031082P04AtanDown ^ 2) = (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanDown) := pow_two q11EdgeS005G031082P04AtanDown
  have hBridge10 : (q11EdgeS005G031082P04AtanDown ^ 2) = N3.frac (1365615091316101361761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4749430506276519455599634949432106964458020360196431347091211570218348630466998147543703735563633173944801 : Int) * (1365615091316101361761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6485893974528286638145209398569962134920050624950094635109573144032062678486294121953993891127200001200455337744517180346154561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G031082P04AtanP5 * (q11EdgeS005G031082P04AtanDown ^ 2)) = N3.frac (6485893974528286638145209398569962134920050624950094635109573144032062678486294121953993891127200001200455337744517180346154561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6485893974528286638145209398569962134920050624950094635109573144032062678486294121953993891127200001200455337744517180346154561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6485893974528286638145209398569962134920050624950094635109573144032062678486294121953993891127200001200455337744517180346154561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G031082P04AtanP5 * (q11EdgeS005G031082P04AtanDown ^ 2)) = q11EdgeS005G031082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G031082P04AtanDown ^ 2) 5 q11EdgeS005G031082P04AtanP5 q11EdgeS005G031082P04AtanP6 q11EdgeS005G031082P04AtanP5_exact hBridge19
def q11EdgeS005G031082P04AtanSeries : QI := ⟨((1266764492531954084361137908900466713668368391947889125533019290904069278344721896789821628387027364533680265186349364895441053318166567829248113937334240519 : Rat) / (45045 * 2 ^ 507)), ((1266764492549121170577668203559083380799873652820350047565561070090038682220006698505069226294867199770175250372549382425697333234873191177305289187884956409 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G031082P04AtanShifted : QI := ⟨((955339134230343128302022767585460245428882773751410249754874564856453820579540736570372856281968639180994035984445735199297408598857059084315276697338216148026920399818839 : Rat) / (4295825958251953125 * 2 ^ 507)), ((191067826846396061845009272284067450507894789565857489787866590927478253913803502228811539531574507323771644045219244670997149877817789840069370947294881694987982184273493 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G031082P04AtanPositive : QI := ⟨((374395380635549663984408907107177629006983941243027435941815594782302438327033940461828254113442273718383551901993965641752586827742075770455623485776772214765067613874603 : Rat) / (859165191650390625 * 2 ^ 507)), ((1871976903179385500854067755831500119829516259314840502173052882305975632656035323298590903621523991940714371810019996098268516792133549693322524528146360012682126413508521 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G031082P04AtanValue : QI := ⟨((-1143525445725 : Rat) / 1099511627776), ((-1143525445723 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a7410ce5e54e6f57 : q11EdgeS005G031082P04AtanSeries.lo = N3.frac (1266764492531954084361137908900466713668368391947889125533019290904069278344721896789821628387027364533680265186349364895441053318166567829248113937334240519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fec3e91e7ccff905 : q11EdgeS005G031082P04AtanSeries.hi = N3.frac (1266764492549121170577668203559083380799873652820350047565561070090038682220006698505069226294867199770175250372549382425697333234873191177305289187884956409) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P04AtanSeries_exact : atser q11EdgeS005G031082P04AtanRatio = q11EdgeS005G031082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G031082P04AtanRatio q11EdgeS005G031082P04AtanDown q11EdgeS005G031082P04AtanUp q11EdgeS005G031082P04AtanH0 q11EdgeS005G031082P04AtanP6 q11EdgeS005G031082P04AtanSeries
    q11EdgeS005G031082P04AtanDown_exact q11EdgeS005G031082P04AtanUp_exact q11EdgeS005G031082P04AtanH0_exact q11EdgeS005G031082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P04AtanDown = N3.frac (36954229681) (549755813888) := by simp only [q11EdgeS005G031082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G031082P04AtanUp = N3.frac (73908459363) (1099511627776) := by simp only [q11EdgeS005G031082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G031082P04AtanH0 = N3.frac (8724664062613531011462926016907846313224501158934537542290229508154646026049167584629222428155919750095666213569037363237) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_211c139524d40a39
  have hBridge7 : q11EdgeS005G031082P04AtanP6 = N3.frac (6485893974528286638145209398569962134920050624950094635109573144032062678486294121953993891127200001200455337744517180346154561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_deda0e01e62edd64
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (36954229681 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G031082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (36954229681 : Int) * (8724664062613531011462926016907846313224501158934537542290229508154646026049167584629222428155919750095666213569037363237 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (322413239659386990136017211845123042069947283543917585581310392006550451713874847921248290834510379724839370978941805471130723637397 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanH0) = N3.frac (322413239659386990136017211845123042069947283543917585581310392006550451713874847921248290834510379724839370978941805471130723637397) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36954229681 : Int) * (6485893974528286638145209398569962134920050624950094635109573144032062678486294121953993891127200001200455337744517180346154561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (239681215621332268057421403944594253681308661366553386308525052566430138648970570393208114767985456830785102272793316380962294732319725041 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanP6) = N3.frac (239681215621332268057421403944594253681308661366553386308525052566430138648970570393208114767985456830785102272793316380962294732319725041) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (239681215621332268057421403944594253681308661366553386308525052566430138648970570393208114767985456830785102272793316380962294732319725041 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (239681215621332268057421403944594253681308661366553386308525052566430138648970570393208114767985456830785102272793316380962294732319725041 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanP6) / (13 : Rat)) = N3.frac (239681215621332268057421403944594253681308661366553386308525052566430138648970570393208114767985456830785102272793316380962294732319725041) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((322413239659386990136017211845123042069947283543917585581310392006550451713874847921248290834510379724839370978941805471130723637397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (239681215621332268057421403944594253681308661366553386308525052566430138648970570393208114767985456830785102272793316380962294732319725041 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1266764492531954084361137908900466713668368391947889125533019290904069278344721896789821628387027364533680265186349364895441053318166567829248113937334240519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanH0) - ((q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanP6) / (13 : Rat))) = N3.frac (1266764492531954084361137908900466713668368391947889125533019290904069278344721896789821628387027364533680265186349364895441053318166567829248113937334240519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((322413239659386990136017211845123042069947283543917585581310392006550451713874847921248290834510379724839370978941805471130723637397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (239681215621332268057421403944594253681308661366553386308525052566430138648970570393208114767985456830785102272793316380962294732319725041 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1266764492531955745351962164733084351598697727986067137002042561119036396423336182150682465753080189465915607325565202236199803775849087897950608913028774649 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanH0) + ((q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanP6) / (13 : Rat))) = N3.frac (1266764492531955745351962164733084351598697727986067137002042561119036396423336182150682465753080189465915607325565202236199803775849087897950608913028774649) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((73908459363 : Int) * 549755813888 - (36954229681 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G031082P04AtanUp - q11EdgeS005G031082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1266764492531955745351962164733084351598697727986067137002042561119036396423336182150682465753080189465915607325565202236199803775849087897950608913028774649 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1266764492549121170577668203559083380799873652820350047565561070090038682220006698505069226294867199770175250372549382425697333234873191177305289187884956409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanH0) + ((q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P04AtanUp - q11EdgeS005G031082P04AtanDown)) = N3.frac (1266764492549121170577668203559083380799873652820350047565561070090038682220006698505069226294867199770175250372549382425697333234873191177305289187884956409) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G031082P04AtanSeries.lo = N3.frac (1266764492531954084361137908900466713668368391947889125533019290904069278344721896789821628387027364533680265186349364895441053318166567829248113937334240519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7410ce5e54e6f57
  have hBridge52 : q11EdgeS005G031082P04AtanSeries.hi = N3.frac (1266764492549121170577668203559083380799873652820350047565561070090038682220006698505069226294867199770175250372549382425697333234873191177305289187884956409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fec3e91e7ccff905
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1266764492531954084361137908900466713668368391947889125533019290904069278344721896789821628387027364533680265186349364895441053318166567829248113937334240519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1266764492531954084361137908900466713668368391947889125533019290904069278344721896789821628387027364533680265186349364895441053318166567829248113937334240519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanH0) - ((q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanP6) / (13 : Rat))) = q11EdgeS005G031082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1266764492549121170577668203559083380799873652820350047565561070090038682220006698505069226294867199770175250372549382425697333234873191177305289187884956409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1266764492549121170577668203559083380799873652820350047565561070090038682220006698505069226294867199770175250372549382425697333234873191177305289187884956409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanH0) + ((q11EdgeS005G031082P04AtanDown * q11EdgeS005G031082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G031082P04AtanUp - q11EdgeS005G031082P04AtanDown)) = q11EdgeS005G031082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_102a6e3d500e9869 : q11EdgeS005G031082P04AtanShifted.lo = N3.frac (955339134230343128302022767585460245428882773751410249754874564856453820579540736570372856281968639180994035984445735199297408598857059084315276697338216148026920399818839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f4c2669f0a54796 : q11EdgeS005G031082P04AtanShifted.hi = N3.frac (191067826846396061845009272284067450507894789565857489787866590927478253913803502228811539531574507323771644045219244670997149877817789840069370947294881694987982184273493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P04AtanShifted_exact : atanS q11EdgeS005G031082P04AtanReduced = q11EdgeS005G031082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G031082P04AtanReduced q11EdgeS005G031082P04AtanRatio q11EdgeS005G031082P04AtanIndex q11EdgeS005G031082P04AtanSeries q11EdgeS005G031082P04AtanShifted
    q11EdgeS005G031082P04AtanIndex_exact q11EdgeS005G031082P04AtanRatio_exact q11EdgeS005G031082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G031082P04AtanSeries.lo = N3.frac (1266764492531954084361137908900466713668368391947889125533019290904069278344721896789821628387027364533680265186349364895441053318166567829248113937334240519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7410ce5e54e6f57
  have hBridge9 : q11EdgeS005G031082P04AtanSeries.hi = N3.frac (1266764492549121170577668203559083380799873652820350047565561070090038682220006698505069226294867199770175250372549382425697333234873191177305289187884956409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fec3e91e7ccff905
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1266764492531954084361137908900466713668368391947889125533019290904069278344721896789821628387027364533680265186349364895441053318166567829248113937334240519 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (955339134230343128302022767585460245428882773751410249754874564856453820579540736570372856281968639180994035984445735199297408598857059084315276697338216148026920399818839 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G031082P04AtanSeries.lo) = N3.frac (955339134230343128302022767585460245428882773751410249754874564856453820579540736570372856281968639180994035984445735199297408598857059084315276697338216148026920399818839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1266764492549121170577668203559083380799873652820350047565561070090038682220006698505069226294867199770175250372549382425697333234873191177305289187884956409 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (191067826846396061845009272284067450507894789565857489787866590927478253913803502228811539531574507323771644045219244670997149877817789840069370947294881694987982184273493 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G031082P04AtanSeries.hi) = N3.frac (191067826846396061845009272284067450507894789565857489787866590927478253913803502228811539531574507323771644045219244670997149877817789840069370947294881694987982184273493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G031082P04AtanShifted.lo = N3.frac (955339134230343128302022767585460245428882773751410249754874564856453820579540736570372856281968639180994035984445735199297408598857059084315276697338216148026920399818839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_102a6e3d500e9869
  have hBridge21 : q11EdgeS005G031082P04AtanShifted.hi = N3.frac (191067826846396061845009272284067450507894789565857489787866590927478253913803502228811539531574507323771644045219244670997149877817789840069370947294881694987982184273493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f4c2669f0a54796
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (955339134230343128302022767585460245428882773751410249754874564856453820579540736570372856281968639180994035984445735199297408598857059084315276697338216148026920399818839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (955339134230343128302022767585460245428882773751410249754874564856453820579540736570372856281968639180994035984445735199297408598857059084315276697338216148026920399818839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G031082P04AtanSeries.lo) = q11EdgeS005G031082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (191067826846396061845009272284067450507894789565857489787866590927478253913803502228811539531574507323771644045219244670997149877817789840069370947294881694987982184273493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (191067826846396061845009272284067450507894789565857489787866590927478253913803502228811539531574507323771644045219244670997149877817789840069370947294881694987982184273493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G031082P04AtanSeries.hi) = q11EdgeS005G031082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G031082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3ae36830ea36397f : q11EdgeS005G031082P04AtanPositive.lo = N3.frac (374395380635549663984408907107177629006983941243027435941815594782302438327033940461828254113442273718383551901993965641752586827742075770455623485776772214765067613874603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7ede61fed4b7be28 : q11EdgeS005G031082P04AtanPositive.hi = N3.frac (1871976903179385500854067755831500119829516259314840502173052882305975632656035323298590903621523991940714371810019996098268516792133549693322524528146360012682126413508521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G031082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G031082P04AtanPositive_exact : atanP q11EdgeS005G031082P04AtanMagnitude = q11EdgeS005G031082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G031082P04AtanMagnitude q11EdgeS005G031082P04AtanReduced q11EdgeS005G031082P04AtanShifted q11EdgeS005G031082P04AtanPositive
    q11EdgeS005G031082P04AtanReduced_exact q11EdgeS005G031082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P04AtanMagnitude = N3.frac (359950569537367710389) (211271702365625000000) := by simp only [q11EdgeS005G031082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 211271702365625000000 < (359950569537367710389 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G031082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G031082P04AtanShifted.lo = N3.frac (955339134230343128302022767585460245428882773751410249754874564856453820579540736570372856281968639180994035984445735199297408598857059084315276697338216148026920399818839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_102a6e3d500e9869
  have hBridge24 : q11EdgeS005G031082P04AtanShifted.hi = N3.frac (191067826846396061845009272284067450507894789565857489787866590927478253913803502228811539531574507323771644045219244670997149877817789840069370947294881694987982184273493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f4c2669f0a54796
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (191067826846396061845009272284067450507894789565857489787866590927478253913803502228811539531574507323771644045219244670997149877817789840069370947294881694987982184273493 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (374395380635549663984408907107177629006983941243027435941815594782302438327033940461828254113442273718383551901993965641752586827742075770455623485776772214765067613874603 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082P04AtanShifted.hi) = N3.frac (374395380635549663984408907107177629006983941243027435941815594782302438327033940461828254113442273718383551901993965641752586827742075770455623485776772214765067613874603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (955339134230343128302022767585460245428882773751410249754874564856453820579540736570372856281968639180994035984445735199297408598857059084315276697338216148026920399818839 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1871976903179385500854067755831500119829516259314840502173052882305975632656035323298590903621523991940714371810019996098268516792133549693322524528146360012682126413508521 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082P04AtanShifted.lo) = N3.frac (1871976903179385500854067755831500119829516259314840502173052882305975632656035323298590903621523991940714371810019996098268516792133549693322524528146360012682126413508521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G031082P04AtanPositive.lo = N3.frac (374395380635549663984408907107177629006983941243027435941815594782302438327033940461828254113442273718383551901993965641752586827742075770455623485776772214765067613874603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ae36830ea36397f
  have hBridge46 : q11EdgeS005G031082P04AtanPositive.hi = N3.frac (1871976903179385500854067755831500119829516259314840502173052882305975632656035323298590903621523991940714371810019996098268516792133549693322524528146360012682126413508521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ede61fed4b7be28
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (374395380635549663984408907107177629006983941243027435941815594782302438327033940461828254113442273718383551901993965641752586827742075770455623485776772214765067613874603 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (374395380635549663984408907107177629006983941243027435941815594782302438327033940461828254113442273718383551901993965641752586827742075770455623485776772214765067613874603 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G031082P04AtanShifted.hi) = q11EdgeS005G031082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1871976903179385500854067755831500119829516259314840502173052882305975632656035323298590903621523991940714371810019996098268516792133549693322524528146360012682126413508521 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1871976903179385500854067755831500119829516259314840502173052882305975632656035323298590903621523991940714371810019996098268516792133549693322524528146360012682126413508521 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G031082P04AtanShifted.lo) = q11EdgeS005G031082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G031082P04AtanValue_exact : atanI q11EdgeS005G031082P04AtanArgument = q11EdgeS005G031082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G031082P04AtanArgument q11EdgeS005G031082P04AtanMagnitude q11EdgeS005G031082P04AtanPositive q11EdgeS005G031082P04AtanValue
    q11EdgeS005G031082P04AtanMagnitude_exact q11EdgeS005G031082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P04AtanArgument = N3.frac (-359950569537367710389) (211271702365625000000) := by simp only [q11EdgeS005G031082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (211271702365625000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-359950569537367710389 : Int) * 1 < (0 : Int) * 211271702365625000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G031082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G031082P04AtanPositive.lo = N3.frac (374395380635549663984408907107177629006983941243027435941815594782302438327033940461828254113442273718383551901993965641752586827742075770455623485776772214765067613874603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ae36830ea36397f
  have hBridge10 : q11EdgeS005G031082P04AtanPositive.hi = N3.frac (1871976903179385500854067755831500119829516259314840502173052882305975632656035323298590903621523991940714371810019996098268516792133549693322524528146360012682126413508521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7ede61fed4b7be28
  have hBridge11 : (-q11EdgeS005G031082P04AtanPositive.hi) = N3.frac (-1871976903179385500854067755831500119829516259314840502173052882305975632656035323298590903621523991940714371810019996098268516792133549693322524528146360012682126413508521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1871976903179385500854067755831500119829516259314840502173052882305975632656035323298590903621523991940714371810019996098268516792133549693322524528146360012682126413508521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1143525445725 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-1871976903179385500854067755831500119829516259314840502173052882305975632656035323298590903621523991940714371810019996098268516792133549693322524528146360012682126413508521 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 249924617675323400968412201894664116595007295239117808628597809393010575084187039589441753549807222075379063662915711581569588923168202881394281904159183422241200043720704 rfl
  have hInt14 : (-1871976903179385500854067755831500119829516259314840502173052882305975632656035323298590903621523991940714371810019996098268516792133549693322524528146360012682126413508521 : Int) * 1099511627776 < ((-1143525445725 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1550000674471670135832663602470560539308296427466080597649171473759947760597558142597043858130128724688069308975340433420996223102093119507365282613216816577758799956279295 rfl
  have hBridge15 : (rdn (-q11EdgeS005G031082P04AtanPositive.hi)) = N3.frac (-1143525445725) 1099511627776 := root129_rdn_cert (-1143525445725 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G031082P04AtanPositive.lo) = N3.frac (-374395380635549663984408907107177629006983941243027435941815594782302438327033940461828254113442273718383551901993965641752586827742075770455623485776772214765067613874603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (374395380635549663984408907107177629006983941243027435941815594782302438327033940461828254113442273718383551901993965641752586827742075770455623485776772214765067613874603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1143525445723 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (-374395380635549663984408907107177629006983941243027435941815594782302438327033940461828254113442273718383551901993965641752586827742075770455623485776772214765067613874603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50019759412201923285019742802835761709064415514879610073562653842836470813855923863224651378003735218894822735405851536724721377996376420711066952536646446035013124227071 rfl
  have hInt19 : (-374395380635549663984408907107177629006983941243027435941815594782302438327033940461828254113442273718383551901993965641752586827742075770455623485776772214765067613874603 : Int) * 1099511627776 ≤ (-1143525445723 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 309965299017196784075195418070209169471596329026160071181991202787755196322493112574072470957983454133794851792245377463788441027055888057040845950938553553964986875772928 rfl
  have hBridge20 : (rup (-q11EdgeS005G031082P04AtanPositive.lo)) = N3.frac (-1143525445723) 1099511627776 := root129_rup_cert (-1143525445723 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G031082P04AtanValue.lo = N3.frac (-1143525445725) (1099511627776) := by simp only [q11EdgeS005G031082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G031082P04AtanValue.hi = N3.frac (-1143525445723) (1099511627776) := by simp only [q11EdgeS005G031082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1143525445725 : Int) * 1099511627776 = (-1143525445725 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G031082P04AtanPositive.hi)) = q11EdgeS005G031082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1143525445723 : Int) * 1099511627776 = (-1143525445723 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G031082P04AtanPositive.lo)) = q11EdgeS005G031082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G031082P04 : EV := ⟨⟨((414253466263 : Rat) / 1099511627776), ((414253466265 : Rat) / 1099511627776)⟩, ⟨((-47846800015 : Rat) / 549755813888), ((-95693600029 : Rat) / 1099511627776)⟩, ⟨((-1143525445725 : Rat) / 1099511627776), ((-1143525445723 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G031082P04AtU_exact : edge q11EdgeS005G031082P04U q11EdgeS005G031082Y = q11EdgeS005G031082P04 := by
  refine q11Edge082_exact q11EdgeS005G031082P04U q11EdgeS005G031082Y q11EdgeS005G031082P04LogArgument q11EdgeS005G031082P04AtanArgument q11EdgeS005G031082P04LogValue q11EdgeS005G031082P04AtanValue q11EdgeS005G031082P04
    q11EdgeS005G031082P04LogArgument_exact q11EdgeS005G031082P04AtanArgument_exact q11EdgeS005G031082P04LogValue_exact q11EdgeS005G031082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G031082P04U = N3.frac (-359950569537367710389) (455325664616049445000) := by simp only [q11EdgeS005G031082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-359950569537367710389 : Int) * 1 < (0 : Int) * 455325664616049445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G031082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (91065132923209889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 91065132923209889 ≤ (42254340473125000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G031082P04LogValue.lo = N3.frac (-47846800015) (274877906944) := by simp only [q11EdgeS005G031082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G031082P04LogValue.hi = N3.frac (-95693600029) (549755813888) := by simp only [q11EdgeS005G031082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-47846800015 : Int) * (549755813888 : Int) = (-47846800015 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P04LogValue.lo) = N3.frac (-47846800015) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-95693600029 : Int) * (1099511627776 : Int) = (-95693600029 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P04LogValue.hi) = N3.frac (-95693600029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G031082P04AtanValue.lo = N3.frac (-1143525445725) (1099511627776) := by simp only [q11EdgeS005G031082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G031082P04AtanValue.hi = N3.frac (-1143525445723) (1099511627776) := by simp only [q11EdgeS005G031082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-95693600029 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1195205227805 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1195205227805) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (100127172534036314265290276864000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-359950569537367710389 : Int) * (-1195205227805 : Int) * (100127172534036314265290276864000 : Int) = (86042960492489813551107202033229 : Int) * 455325664616049445000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P04LogValue.hi) - (1 : Rat))) = N3.frac (86042960492489813551107202033229) (100127172534036314265290276864000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (42254340473125000 : Int) * (-1143525445725 : Int) * (12515896566754539283161284608 : Int) = (-6039864190418271626080078125 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G031082Y * q11EdgeS005G031082P04AtanValue.lo) = N3.frac (-6039864190418271626080078125) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (100127172534036314265290276864000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (100127172534036314265290276864000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((86042960492489813551107202033229 : Int) * 12515896566754539283161284608 + (-6039864190418271626080078125 : Int) * 100127172534036314265290276864000) * (100127172534036314265290276864000 : Int) = (37724046969143640542466577033229 : Int) * 100127172534036314265290276864000 * 12515896566754539283161284608 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P04AtanValue.lo)) = N3.frac (37724046969143640542466577033229) (100127172534036314265290276864000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-47846800015 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-597602613903 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P04LogValue.lo) - (1 : Rat)) = N3.frac (-597602613903) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (455325664616049445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (250317931335090785663225692160000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-359950569537367710389 : Int) * (-597602613903 : Int) * (250317931335090785663225692160000 : Int) = (215107401231404509162536688938267 : Int) * 455325664616049445000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P04LogValue.lo) - (1 : Rat))) = N3.frac (215107401231404509162536688938267) (250317931335090785663225692160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (91065132923209889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (42254340473125000 : Int) * (-1143525445723 : Int) * (12515896566754539283161284608 : Int) = (-6039864190407708040961796875 : Int) * 91065132923209889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G031082Y * q11EdgeS005G031082P04AtanValue.hi) = N3.frac (-6039864190407708040961796875) (12515896566754539283161284608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (250317931335090785663225692160000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12515896566754539283161284608 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (250317931335090785663225692160000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((215107401231404509162536688938267 : Int) * 12515896566754539283161284608 + (-6039864190407708040961796875 : Int) * 250317931335090785663225692160000) * (250317931335090785663225692160000 : Int) = (94310117423250348343300751438267 : Int) * 250317931335090785663225692160000 * 12515896566754539283161284608 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P04AtanValue.hi)) = N3.frac (94310117423250348343300751438267) (250317931335090785663225692160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (100127172534036314265290276864000 : Nat) := by decide +kernel
  have hInt79 : (414253466263 : Int) * 100127172534036314265290276864000 ≤ (37724046969143640542466577033229 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (37724046969143640542466577033229 : Int) * 1099511627776 < ((414253466263 : Int)+1) * 100127172534036314265290276864000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P04AtanValue.lo))) = N3.frac (414253466263) 1099511627776 := root129_rdn_cert (414253466263 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (250317931335090785663225692160000 : Nat) := by decide +kernel
  have hInt83 : ((414253466265 : Int)-1) * 250317931335090785663225692160000 < (94310117423250348343300751438267 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (94310117423250348343300751438267 : Int) * 1099511627776 ≤ (414253466265 : Int) * 250317931335090785663225692160000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P04AtanValue.hi))) = N3.frac (414253466265) 1099511627776 := root129_rup_cert (414253466265 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G031082P04.g.lo = N3.frac (414253466263) (1099511627776) := by simp only [q11EdgeS005G031082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (414253466263 : Int) * 1099511627776 = (414253466263 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P04AtanValue.lo))) = q11EdgeS005G031082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G031082P04.g.hi = N3.frac (414253466265) (1099511627776) := by simp only [q11EdgeS005G031082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (414253466265 : Int) * 1099511627776 = (414253466265 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G031082Y * q11EdgeS005G031082P04AtanValue.hi))) = q11EdgeS005G031082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G031082P04.l.lo = N3.frac (-47846800015) (549755813888) := by simp only [q11EdgeS005G031082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-47846800015 : Int) * 549755813888 = (-47846800015 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P04LogValue.lo) = q11EdgeS005G031082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G031082P04.l.hi = N3.frac (-95693600029) (1099511627776) := by simp only [q11EdgeS005G031082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-95693600029 : Int) * 1099511627776 = (-95693600029 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G031082P04LogValue.hi) = q11EdgeS005G031082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G031082P04.a.lo = N3.frac (-1143525445725) (1099511627776) := by simp only [q11EdgeS005G031082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1143525445725 : Int) * 1099511627776 = (-1143525445725 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G031082P04AtanValue.lo = q11EdgeS005G031082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G031082P04.a.hi = N3.frac (-1143525445723) (1099511627776) := by simp only [q11EdgeS005G031082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1143525445723 : Int) * 1099511627776 = (-1143525445723 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G031082P04AtanValue.hi = q11EdgeS005G031082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G031082P04_exact : edge (q11EdgeS005G031082X - pinnedEdge 4) q11EdgeS005G031082Y = q11EdgeS005G031082P04 := by
  rw [q11EdgeS005G031082P04U_exact]
  exact q11EdgeS005G031082P04AtU_exact

end Li2Lean.P0.Q11Data
end
