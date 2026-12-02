/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G017.Coordinates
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

def q11EdgeS005G017082P07U : Rat := ((-324565049349536592493 : Rat) / 567780582927804730625)
def q11EdgeS005G017082P07LogArgument : Rat := ((442546772811095371766518374430617543955049 : Rat) / 322374790349837744734053065670128812890625)
def q11EdgeS005G017082P07AtanArgument : Rat := ((-324565049349536592493 : Rat) / 580692949459375000000)
theorem q11EdgeS005G017082P07U_exact : q11EdgeS005G017082X - pinnedEdge 7 = q11EdgeS005G017082P07U := by
  have hBridge1 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (567780582927804730625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2513504851553949835681 : Int) * 32 - (36 : Int) * 4542244663422437845000) * (567780582927804730625 : Int) = (-324565049349536592493 : Int) * 4542244663422437845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082X - pinnedEdge 7) = N3.frac (-324565049349536592493) (567780582927804730625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G017082P07U = N3.frac (-324565049349536592493) (567780582927804730625) := by simp only [q11EdgeS005G017082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (567780582927804730625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (567780582927804730625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-324565049349536592493 : Int) * 567780582927804730625 = (-324565049349536592493 : Int) * 567780582927804730625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G017082X - pinnedEdge 7) = q11EdgeS005G017082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G017082P07LogArgument_exact : q11EdgeS005G017082P07U ^ 2 + q11EdgeS005G017082Y ^ 2 = q11EdgeS005G017082P07LogArgument := by
  have hBridge1 : q11EdgeS005G017082P07U = N3.frac (-324565049349536592493) (567780582927804730625) := by simp only [q11EdgeS005G017082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (567780582927804730625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (567780582927804730625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (322374790349837744734053065670128812890625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-324565049349536592493 : Int) * (-324565049349536592493 : Int) * (322374790349837744734053065670128812890625 : Int) = (105342471259267123661742983805617543955049 : Int) * 567780582927804730625 * 567780582927804730625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P07U * q11EdgeS005G017082P07U) = N3.frac (105342471259267123661742983805617543955049) (322374790349837744734053065670128812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P07U ^ 2) = (q11EdgeS005G017082P07U * q11EdgeS005G017082P07U) := pow_two q11EdgeS005G017082P07U
  have hBridge8 : (q11EdgeS005G017082P07U ^ 2) = N3.frac (105342471259267123661742983805617543955049) (322374790349837744734053065670128812890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (825279463295584626519175848115529761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (929108719135000000 : Int) * (929108719135000000 : Int) * (825279463295584626519175848115529761 : Int) = (863243011972680315148225000000000000 : Int) * 908448932684487569 * 908448932684487569 := by decide +kernel
  have hBridge14 : (q11EdgeS005G017082Y * q11EdgeS005G017082Y) = N3.frac (863243011972680315148225000000000000) (825279463295584626519175848115529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G017082Y ^ 2) = (q11EdgeS005G017082Y * q11EdgeS005G017082Y) := pow_two q11EdgeS005G017082Y
  have hBridge16 : (q11EdgeS005G017082Y ^ 2) = N3.frac (863243011972680315148225000000000000) (825279463295584626519175848115529761) := hBridge15.trans hBridge14
  have hInt17 : (322374790349837744734053065670128812890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (825279463295584626519175848115529761 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (322374790349837744734053065670128812890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((105342471259267123661742983805617543955049 : Int) * 825279463295584626519175848115529761 + (863243011972680315148225000000000000 : Int) * 322374790349837744734053065670128812890625) * (322374790349837744734053065670128812890625 : Int) = (442546772811095371766518374430617543955049 : Int) * 322374790349837744734053065670128812890625 * 825279463295584626519175848115529761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G017082P07U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = N3.frac (442546772811095371766518374430617543955049) (322374790349837744734053065670128812890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082P07LogArgument = N3.frac (442546772811095371766518374430617543955049) (322374790349837744734053065670128812890625) := by simp only [q11EdgeS005G017082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (322374790349837744734053065670128812890625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (322374790349837744734053065670128812890625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (442546772811095371766518374430617543955049 : Int) * 322374790349837744734053065670128812890625 = (442546772811095371766518374430617543955049 : Int) * 322374790349837744734053065670128812890625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G017082P07U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = q11EdgeS005G017082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G017082P07AtanArgument_exact : q11EdgeS005G017082P07U / q11EdgeS005G017082Y = q11EdgeS005G017082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G017082P07U = N3.frac (-324565049349536592493) (567780582927804730625) := by simp only [q11EdgeS005G017082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (567780582927804730625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (580692949459375000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (929108719135000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-324565049349536592493 : Int) * 908448932684487569 * (580692949459375000000 : Int) = (-324565049349536592493 : Int) * 567780582927804730625 * (929108719135000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P07U / q11EdgeS005G017082Y) = N3.frac (-324565049349536592493) (580692949459375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G017082P07AtanArgument = N3.frac (-324565049349536592493) (580692949459375000000) := by simp only [q11EdgeS005G017082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (580692949459375000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (580692949459375000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-324565049349536592493 : Int) * 580692949459375000000 = (-324565049349536592493 : Int) * 580692949459375000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P07U / q11EdgeS005G017082Y) = q11EdgeS005G017082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G017082P07LogK : Int := 1
def q11EdgeS005G017082P07LogDown : Rat := ((377344427283 : Rat) / 549755813888)
def q11EdgeS005G017082P07LogUp : Rat := ((754688854567 : Rat) / 1099511627776)
def q11EdgeS005G017082P07LogY : Rat := ((-172411386605 : Rat) / 927100241171)
theorem q11EdgeS005G017082P07LogK_exact : logRed q11EdgeS005G017082P07LogArgument = q11EdgeS005G017082P07LogK := by
  have hBridge1 : q11EdgeS005G017082P07LogArgument = N3.frac (442546772811095371766518374430617543955049) (322374790349837744734053065670128812890625) := by simp only [q11EdgeS005G017082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (322374790349837744734053065670128812890625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-122062300789549316070266140819193480207551 : Int) * 442546772811095371766518374430617543955049 + (167563590309565459091391385261298031478872 : Int) * 322374790349837744734053065670128812890625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G017082P07LogArgument.num = (442546772811095371766518374430617543955049 : Int) ∧ q11EdgeS005G017082P07LogArgument.den = (322374790349837744734053065670128812890625 : Nat) := N3.canonical hInt2 (-122062300789549316070266140819193480207551) (167563590309565459091391385261298031478872) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 442546772811095371766518374430617543955049 := by decide +kernel
  have hInt6 : (442546772811095371766518374430617543955049 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 442546772811095371766518374430617543955049 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 137 ≤ 322374790349837744734053065670128812890625 := by decide +kernel
  have hInt9 : (322374790349837744734053065670128812890625 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 322374790349837744734053065670128812890625 = 137 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (322374790349837744734053065670128812890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (644749580699675489468106131340257625781250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (442546772811095371766518374430617543955049 : Int) * 1 * (644749580699675489468106131340257625781250 : Int) = (442546772811095371766518374430617543955049 : Int) * 322374790349837744734053065670128812890625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P07LogArgument / pow2z (1 : Int)) = N3.frac (442546772811095371766518374430617543955049) (644749580699675489468106131340257625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (644749580699675489468106131340257625781250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (442546772811095371766518374430617543955049 : Int) * 3 ≤ (4 : Int) * 644749580699675489468106131340257625781250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G017082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (644749580699675489468106131340257625781250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 644749580699675489468106131340257625781250 ≤ (442546772811095371766518374430617543955049 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G017082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 137 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G017082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G017082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 442546772811095371766518374430617543955049 : Int) - (Nat.log2 322374790349837744734053065670128812890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G017082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G017082P07LogDown_exact : rdn (q11EdgeS005G017082P07LogArgument / pow2z q11EdgeS005G017082P07LogK) = q11EdgeS005G017082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G017082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P07LogArgument = N3.frac (442546772811095371766518374430617543955049) (322374790349837744734053065670128812890625) := by simp only [q11EdgeS005G017082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (322374790349837744734053065670128812890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (644749580699675489468106131340257625781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (442546772811095371766518374430617543955049 : Int) * 1 * (644749580699675489468106131340257625781250 : Int) = (442546772811095371766518374430617543955049 : Int) * 322374790349837744734053065670128812890625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P07LogArgument / pow2z q11EdgeS005G017082P07LogK) = N3.frac (442546772811095371766518374430617543955049) (644749580699675489468106131340257625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (644749580699675489468106131340257625781250 : Nat) := by decide +kernel
  have hInt17 : (754688854566 : Int) * 644749580699675489468106131340257625781250 ≤ (442546772811095371766518374430617543955049 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (442546772811095371766518374430617543955049 : Int) * 1099511627776 < ((754688854566 : Int)+1) * 644749580699675489468106131340257625781250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G017082P07LogArgument / pow2z q11EdgeS005G017082P07LogK)) = N3.frac (754688854566) 1099511627776 := root129_rdn_cert (754688854566 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P07LogDown = N3.frac (377344427283) (549755813888) := by simp only [q11EdgeS005G017082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (754688854566 : Int) * 549755813888 = (377344427283 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G017082P07LogArgument / pow2z q11EdgeS005G017082P07LogK)) = q11EdgeS005G017082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P07LogUp_exact : rup (q11EdgeS005G017082P07LogArgument / pow2z q11EdgeS005G017082P07LogK) = q11EdgeS005G017082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G017082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P07LogArgument = N3.frac (442546772811095371766518374430617543955049) (322374790349837744734053065670128812890625) := by simp only [q11EdgeS005G017082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (322374790349837744734053065670128812890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (644749580699675489468106131340257625781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (442546772811095371766518374430617543955049 : Int) * 1 * (644749580699675489468106131340257625781250 : Int) = (442546772811095371766518374430617543955049 : Int) * 322374790349837744734053065670128812890625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P07LogArgument / pow2z q11EdgeS005G017082P07LogK) = N3.frac (442546772811095371766518374430617543955049) (644749580699675489468106131340257625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (644749580699675489468106131340257625781250 : Nat) := by decide +kernel
  have hInt17 : ((754688854567 : Int)-1) * 644749580699675489468106131340257625781250 < (442546772811095371766518374430617543955049 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (442546772811095371766518374430617543955049 : Int) * 1099511627776 ≤ (754688854567 : Int) * 644749580699675489468106131340257625781250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G017082P07LogArgument / pow2z q11EdgeS005G017082P07LogK)) = N3.frac (754688854567) 1099511627776 := root129_rup_cert (754688854567 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P07LogUp = N3.frac (754688854567) (1099511627776) := by simp only [q11EdgeS005G017082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (754688854567 : Int) * 1099511627776 = (754688854567 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G017082P07LogArgument / pow2z q11EdgeS005G017082P07LogK)) = q11EdgeS005G017082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P07LogY_exact : logCoordinate q11EdgeS005G017082P07LogDown = q11EdgeS005G017082P07LogY := by
  have hBridge1 : q11EdgeS005G017082P07LogDown = N3.frac (377344427283) (549755813888) := by simp only [q11EdgeS005G017082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((377344427283 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-172411386605 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082P07LogDown - (1 : Rat)) = N3.frac (-172411386605) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((377344427283 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (927100241171 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P07LogDown + (1 : Rat)) = N3.frac (927100241171) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-172411386605 : Int) * 549755813888 * (927100241171 : Int) = (-172411386605 : Int) * 549755813888 * (927100241171 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G017082P07LogDown - (1 : Rat)) / (q11EdgeS005G017082P07LogDown + (1 : Rat))) = N3.frac (-172411386605) (927100241171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G017082P07LogDown = ((q11EdgeS005G017082P07LogDown - (1 : Rat)) / (q11EdgeS005G017082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G017082P07LogDown = N3.frac (-172411386605) (927100241171) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G017082P07LogY = N3.frac (-172411386605) (927100241171) := by simp only [q11EdgeS005G017082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-172411386605 : Int) * 927100241171 = (-172411386605 : Int) * 927100241171 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G017082P07LogDown = q11EdgeS005G017082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G017082P07LogH0 : Rat := ((328914804361191024556751388435316780491744398208772015183463196379710043029705726301155274017074286809731285035802758687068 : Rat) / 325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293)
def q11EdgeS005G017082P07LogH1 : Rat := ((128756519066194301893648364018538765674745456868921956649321431014871225040611553201510444057265831 : Rat) / 378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773)
def q11EdgeS005G017082P07LogH2 : Rat := ((451212291967306679299560677763428452398559791836274000930517694376789240928 : Rat) / 2200206296788315337177861738931260418974848272805466104923325500638031155265)
def q11EdgeS005G017082P07LogH3 : Rat := ((75160805525637283470326405912679316150637951428319 : Rat) / 511964692270414472841724535965978364668053016976133)
def q11EdgeS005G017082P07LogH4 : Rat := ((9722194605052118958797876 : Rat) / 85091970860753309981672859)
def q11EdgeS005G017082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P07LogP1 : Rat := ((29725686231058773426025 : Rat) / 859514857179326363451241)
def q11EdgeS005G017082P07LogP2 : Rat := ((883616421907357146202483533439156716147300625 : Rat) / 738765789711997796308404813803720583936584440081)
def q11EdgeS005G017082P07LogP3 : Rat := ((26266104506228946242878065952592155649054856447475059671286873765625 : Rat) / 634980172233280039589570487426049182965324176855834373715245454729590521)
def q11EdgeS005G017082P07LogP4 : Rat := ((780777981064360590015721473022598035628078560681425967453258279263497023501192474125390625 : Rat) / 545774892048791749019020801150232168158095453585796190461525156199145294004450187847840279286561)
def q11EdgeS005G017082P07LogP5 : Rat := ((23209161281238731312361402912060094739098920007034459047870272030679314425520392473983502891436279747472666015625 : Rat) / 469101628391379503834967005139645893241914683834373330365885848498639887372706662862501855023110641840787514373190072201)
def q11EdgeS005G017082P07LogP6 : Rat := ((689908245932140555919435093434019986112705487358577564512001547435064401762202962790493475780314744847572589023264983776153867431640625 : Rat) / 403199819129405983379924131894744668907150917391279396654736020317450351941710870644862365317370829015748609094245428684895389385785396333051441)
theorem q11EdgeS005G017082P07LogH6_exact : hsum (q11EdgeS005G017082P07LogY ^ 2) 6 0 = q11EdgeS005G017082P07LogH6 := by
  have hBridge1 : q11EdgeS005G017082P07LogY = N3.frac (-172411386605) (927100241171) := by simp only [q11EdgeS005G017082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-172411386605 : Int) * (-172411386605 : Int) * (859514857179326363451241 : Int) = (29725686231058773426025 : Int) * 927100241171 * 927100241171 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) = N3.frac (29725686231058773426025) (859514857179326363451241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P07LogY ^ 2) = (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) := pow_two q11EdgeS005G017082P07LogY
  have hBridge8 : (q11EdgeS005G017082P07LogY ^ 2) = N3.frac (29725686231058773426025) (859514857179326363451241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G017082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G017082P07LogH5_exact : hsum (q11EdgeS005G017082P07LogY ^ 2) 5 1 = q11EdgeS005G017082P07LogH5 := by
  have hBridge1 : q11EdgeS005G017082P07LogY = N3.frac (-172411386605) (927100241171) := by simp only [q11EdgeS005G017082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-172411386605 : Int) * (-172411386605 : Int) * (859514857179326363451241 : Int) = (29725686231058773426025 : Int) * 927100241171 * 927100241171 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) = N3.frac (29725686231058773426025) (859514857179326363451241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P07LogY ^ 2) = (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) := pow_two q11EdgeS005G017082P07LogY
  have hBridge8 : (q11EdgeS005G017082P07LogY ^ 2) = N3.frac (29725686231058773426025) (859514857179326363451241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29725686231058773426025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 859514857179326363451241 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH6)) = q11EdgeS005G017082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P07LogY ^ 2) 5 0 q11EdgeS005G017082P07LogH6 q11EdgeS005G017082P07LogH5 q11EdgeS005G017082P07LogH6_exact hBridge32
theorem q11EdgeS005G017082P07LogH4_exact : hsum (q11EdgeS005G017082P07LogY ^ 2) 4 2 = q11EdgeS005G017082P07LogH4 := by
  have hBridge1 : q11EdgeS005G017082P07LogY = N3.frac (-172411386605) (927100241171) := by simp only [q11EdgeS005G017082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-172411386605 : Int) * (-172411386605 : Int) * (859514857179326363451241 : Int) = (29725686231058773426025 : Int) * 927100241171 * 927100241171 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) = N3.frac (29725686231058773426025) (859514857179326363451241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P07LogY ^ 2) = (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) := pow_two q11EdgeS005G017082P07LogY
  have hBridge8 : (q11EdgeS005G017082P07LogY ^ 2) = N3.frac (29725686231058773426025) (859514857179326363451241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P07LogH4 = N3.frac (9722194605052118958797876) (85091970860753309981672859) := by simp only [q11EdgeS005G017082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9454663428972589997963651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29725686231058773426025 : Int) * (1 : Int) * (9454663428972589997963651 : Int) = (29725686231058773426025 : Int) * 859514857179326363451241 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH5) = N3.frac (29725686231058773426025) (9454663428972589997963651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9454663428972589997963651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (85091970860753309981672859 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9454663428972589997963651 + (29725686231058773426025 : Int) * 9) * (85091970860753309981672859 : Int) = (9722194605052118958797876 : Int) * 9 * 9454663428972589997963651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH5)) = N3.frac (9722194605052118958797876) (85091970860753309981672859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85091970860753309981672859 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (85091970860753309981672859 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9722194605052118958797876 : Int) * 85091970860753309981672859 = (9722194605052118958797876 : Int) * 85091970860753309981672859 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH5)) = q11EdgeS005G017082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P07LogY ^ 2) 4 1 q11EdgeS005G017082P07LogH5 q11EdgeS005G017082P07LogH4 q11EdgeS005G017082P07LogH5_exact hBridge32
theorem q11EdgeS005G017082P07LogH3_exact : hsum (q11EdgeS005G017082P07LogY ^ 2) 3 3 = q11EdgeS005G017082P07LogH3 := by
  have hBridge1 : q11EdgeS005G017082P07LogY = N3.frac (-172411386605) (927100241171) := by simp only [q11EdgeS005G017082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-172411386605 : Int) * (-172411386605 : Int) * (859514857179326363451241 : Int) = (29725686231058773426025 : Int) * 927100241171 * 927100241171 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) = N3.frac (29725686231058773426025) (859514857179326363451241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P07LogY ^ 2) = (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) := pow_two q11EdgeS005G017082P07LogY
  have hBridge8 : (q11EdgeS005G017082P07LogY ^ 2) = N3.frac (29725686231058773426025) (859514857179326363451241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P07LogH3 = N3.frac (75160805525637283470326405912679316150637951428319) (511964692270414472841724535965978364668053016976133) := by simp only [q11EdgeS005G017082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P07LogH4 = N3.frac (9722194605052118958797876) (85091970860753309981672859) := by simp only [q11EdgeS005G017082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (85091970860753309981672859 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (73137813181487781834532076566568337809721859568019 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29725686231058773426025 : Int) * (9722194605052118958797876 : Int) * (73137813181487781834532076566568337809721859568019 : Int) = (288998906307071662256332763730139762988013122900 : Int) * 859514857179326363451241 * 85091970860753309981672859 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH4) = N3.frac (288998906307071662256332763730139762988013122900) (73137813181487781834532076566568337809721859568019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (73137813181487781834532076566568337809721859568019 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (511964692270414472841724535965978364668053016976133 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 73137813181487781834532076566568337809721859568019 + (288998906307071662256332763730139762988013122900 : Int) * 7) * (511964692270414472841724535965978364668053016976133 : Int) = (75160805525637283470326405912679316150637951428319 : Int) * 7 * 73137813181487781834532076566568337809721859568019 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH4)) = N3.frac (75160805525637283470326405912679316150637951428319) (511964692270414472841724535965978364668053016976133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (511964692270414472841724535965978364668053016976133 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (511964692270414472841724535965978364668053016976133 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (75160805525637283470326405912679316150637951428319 : Int) * 511964692270414472841724535965978364668053016976133 = (75160805525637283470326405912679316150637951428319 : Int) * 511964692270414472841724535965978364668053016976133 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH4)) = q11EdgeS005G017082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P07LogY ^ 2) 3 2 q11EdgeS005G017082P07LogH4 q11EdgeS005G017082P07LogH3 q11EdgeS005G017082P07LogH4_exact hBridge32
theorem q11EdgeS005G017082P07LogH2_exact : hsum (q11EdgeS005G017082P07LogY ^ 2) 2 4 = q11EdgeS005G017082P07LogH2 := by
  have hBridge1 : q11EdgeS005G017082P07LogY = N3.frac (-172411386605) (927100241171) := by simp only [q11EdgeS005G017082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-172411386605 : Int) * (-172411386605 : Int) * (859514857179326363451241 : Int) = (29725686231058773426025 : Int) * 927100241171 * 927100241171 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) = N3.frac (29725686231058773426025) (859514857179326363451241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P07LogY ^ 2) = (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) := pow_two q11EdgeS005G017082P07LogY
  have hBridge8 : (q11EdgeS005G017082P07LogY ^ 2) = N3.frac (29725686231058773426025) (859514857179326363451241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P07LogH2 = N3.frac (451212291967306679299560677763428452398559791836274000930517694376789240928) (2200206296788315337177861738931260418974848272805466104923325500638031155265) := by simp only [q11EdgeS005G017082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P07LogH3 = N3.frac (75160805525637283470326405912679316150637951428319) (511964692270414472841724535965978364668053016976133) := by simp only [q11EdgeS005G017082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (511964692270414472841724535965978364668053016976133 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (440041259357663067435572347786252083794969654561093220984665100127606231053 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29725686231058773426025 : Int) * (75160805525637283470326405912679316150637951428319 : Int) * (440041259357663067435572347786252083794969654561093220984665100127606231053 : Int) = (2234206521928722372797665995435273720718027455036155989170518849836601975 : Int) * 859514857179326363451241 * 511964692270414472841724535965978364668053016976133 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH3) = N3.frac (2234206521928722372797665995435273720718027455036155989170518849836601975) (440041259357663067435572347786252083794969654561093220984665100127606231053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (440041259357663067435572347786252083794969654561093220984665100127606231053 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2200206296788315337177861738931260418974848272805466104923325500638031155265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 440041259357663067435572347786252083794969654561093220984665100127606231053 + (2234206521928722372797665995435273720718027455036155989170518849836601975 : Int) * 5) * (2200206296788315337177861738931260418974848272805466104923325500638031155265 : Int) = (451212291967306679299560677763428452398559791836274000930517694376789240928 : Int) * 5 * 440041259357663067435572347786252083794969654561093220984665100127606231053 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH3)) = N3.frac (451212291967306679299560677763428452398559791836274000930517694376789240928) (2200206296788315337177861738931260418974848272805466104923325500638031155265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2200206296788315337177861738931260418974848272805466104923325500638031155265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2200206296788315337177861738931260418974848272805466104923325500638031155265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (451212291967306679299560677763428452398559791836274000930517694376789240928 : Int) * 2200206296788315337177861738931260418974848272805466104923325500638031155265 = (451212291967306679299560677763428452398559791836274000930517694376789240928 : Int) * 2200206296788315337177861738931260418974848272805466104923325500638031155265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH3)) = q11EdgeS005G017082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P07LogY ^ 2) 2 3 q11EdgeS005G017082P07LogH3 q11EdgeS005G017082P07LogH2 q11EdgeS005G017082P07LogH3_exact hBridge32
theorem q11EdgeS005G017082P07LogH1_exact : hsum (q11EdgeS005G017082P07LogY ^ 2) 1 5 = q11EdgeS005G017082P07LogH1 := by
  have hBridge1 : q11EdgeS005G017082P07LogY = N3.frac (-172411386605) (927100241171) := by simp only [q11EdgeS005G017082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-172411386605 : Int) * (-172411386605 : Int) * (859514857179326363451241 : Int) = (29725686231058773426025 : Int) * 927100241171 * 927100241171 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) = N3.frac (29725686231058773426025) (859514857179326363451241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P07LogY ^ 2) = (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) := pow_two q11EdgeS005G017082P07LogY
  have hBridge8 : (q11EdgeS005G017082P07LogY ^ 2) = N3.frac (29725686231058773426025) (859514857179326363451241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P07LogH1 = N3.frac (128756519066194301893648364018538765674745456868921956649321431014871225040611553201510444057265831) (378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773) := by simp only [q11EdgeS005G017082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P07LogH2 = N3.frac (451212291967306679299560677763428452398559791836274000930517694376789240928) (2200206296788315337177861738931260418974848272805466104923325500638031155265) := by simp only [q11EdgeS005G017082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2200206296788315337177861738931260418974848272805466104923325500638031155265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29725686231058773426025 : Int) * (451212291967306679299560677763428452398559791836274000930517694376789240928 : Int) * (378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773 : Int) = (2682519002923407870254558952835134830225407090603036652709119932868662125583559808659339542070240 : Int) * 859514857179326363451241 * 2200206296788315337177861738931260418974848272805466104923325500638031155265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH2) = N3.frac (2682519002923407870254558952835134830225407090603036652709119932868662125583559808659339542070240) (378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773 + (2682519002923407870254558952835134830225407090603036652709119932868662125583559808659339542070240 : Int) * 3) * (378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773 : Int) = (128756519066194301893648364018538765674745456868921956649321431014871225040611553201510444057265831 : Int) * 3 * 378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH2)) = N3.frac (128756519066194301893648364018538765674745456868921956649321431014871225040611553201510444057265831) (378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (128756519066194301893648364018538765674745456868921956649321431014871225040611553201510444057265831 : Int) * 378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773 = (128756519066194301893648364018538765674745456868921956649321431014871225040611553201510444057265831 : Int) * 378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH2)) = q11EdgeS005G017082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P07LogY ^ 2) 1 4 q11EdgeS005G017082P07LogH2 q11EdgeS005G017082P07LogH1 q11EdgeS005G017082P07LogH2_exact hBridge32
theorem q11EdgeS005G017082P07LogH0_exact : hsum (q11EdgeS005G017082P07LogY ^ 2) 0 6 = q11EdgeS005G017082P07LogH0 := by
  have hBridge1 : q11EdgeS005G017082P07LogY = N3.frac (-172411386605) (927100241171) := by simp only [q11EdgeS005G017082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-172411386605 : Int) * (-172411386605 : Int) * (859514857179326363451241 : Int) = (29725686231058773426025 : Int) * 927100241171 * 927100241171 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) = N3.frac (29725686231058773426025) (859514857179326363451241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P07LogY ^ 2) = (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) := pow_two q11EdgeS005G017082P07LogY
  have hBridge8 : (q11EdgeS005G017082P07LogY ^ 2) = N3.frac (29725686231058773426025) (859514857179326363451241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P07LogH0 = N3.frac (328914804361191024556751388435316780491744398208772015183463196379710043029705726301155274017074286809731285035802758687068) (325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293) := by simp only [q11EdgeS005G017082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P07LogH1 = N3.frac (128756519066194301893648364018538765674745456868921956649321431014871225040611553201510444057265831) (378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773) := by simp only [q11EdgeS005G017082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (29725686231058773426025 : Int) * (128756519066194301893648364018538765674745456868921956649321431014871225040611553201510444057265831 : Int) * (325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293 : Int) = (3827375885965028399119253873542176475097522311551297239904303370152601080420008937441488486058612014065537575182038651775 : Int) * 859514857179326363451241 * 378222000189812682070181415197110892533560149334956759989836933246007688745083980178553313545586773 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH1) = N3.frac (3827375885965028399119253873542176475097522311551297239904303370152601080420008937441488486058612014065537575182038651775) (325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293 + (3827375885965028399119253873542176475097522311551297239904303370152601080420008937441488486058612014065537575182038651775 : Int) * 1) * (325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293 : Int) = (328914804361191024556751388435316780491744398208772015183463196379710043029705726301155274017074286809731285035802758687068 : Int) * 1 * 325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH1)) = N3.frac (328914804361191024556751388435316780491744398208772015183463196379710043029705726301155274017074286809731285035802758687068) (325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (328914804361191024556751388435316780491744398208772015183463196379710043029705726301155274017074286809731285035802758687068 : Int) * 325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293 = (328914804361191024556751388435316780491744398208772015183463196379710043029705726301155274017074286809731285035802758687068 : Int) * 325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P07LogY ^ 2) * q11EdgeS005G017082P07LogH1)) = q11EdgeS005G017082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P07LogY ^ 2) 0 5 q11EdgeS005G017082P07LogH1 q11EdgeS005G017082P07LogH0 q11EdgeS005G017082P07LogH1_exact hBridge32
theorem q11EdgeS005G017082P07LogP0_exact : (q11EdgeS005G017082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P07LogP0 := by
  have hBridge1 : q11EdgeS005G017082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G017082P07LogP1_exact : (q11EdgeS005G017082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P07LogP1 := by
  have hBridge1 : q11EdgeS005G017082P07LogP1 = N3.frac (29725686231058773426025) (859514857179326363451241) := by simp only [q11EdgeS005G017082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P07LogY = N3.frac (-172411386605) (927100241171) := by simp only [q11EdgeS005G017082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-172411386605 : Int) * (-172411386605 : Int) * (859514857179326363451241 : Int) = (29725686231058773426025 : Int) * 927100241171 * 927100241171 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) = N3.frac (29725686231058773426025) (859514857179326363451241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P07LogY ^ 2) = (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) := pow_two q11EdgeS005G017082P07LogY
  have hBridge10 : (q11EdgeS005G017082P07LogY ^ 2) = N3.frac (29725686231058773426025) (859514857179326363451241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (29725686231058773426025 : Int) * (859514857179326363451241 : Int) = (29725686231058773426025 : Int) * 1 * 859514857179326363451241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P07LogP0 * (q11EdgeS005G017082P07LogY ^ 2)) = N3.frac (29725686231058773426025) (859514857179326363451241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29725686231058773426025 : Int) * 859514857179326363451241 = (29725686231058773426025 : Int) * 859514857179326363451241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P07LogP0 * (q11EdgeS005G017082P07LogY ^ 2)) = q11EdgeS005G017082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P07LogY ^ 2) 0 q11EdgeS005G017082P07LogP0 q11EdgeS005G017082P07LogP1 q11EdgeS005G017082P07LogP0_exact hBridge19
theorem q11EdgeS005G017082P07LogP2_exact : (q11EdgeS005G017082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P07LogP2 := by
  have hBridge1 : q11EdgeS005G017082P07LogP2 = N3.frac (883616421907357146202483533439156716147300625) (738765789711997796308404813803720583936584440081) := by simp only [q11EdgeS005G017082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P07LogP1 = N3.frac (29725686231058773426025) (859514857179326363451241) := by simp only [q11EdgeS005G017082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P07LogY = N3.frac (-172411386605) (927100241171) := by simp only [q11EdgeS005G017082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-172411386605 : Int) * (-172411386605 : Int) * (859514857179326363451241 : Int) = (29725686231058773426025 : Int) * 927100241171 * 927100241171 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) = N3.frac (29725686231058773426025) (859514857179326363451241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P07LogY ^ 2) = (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) := pow_two q11EdgeS005G017082P07LogY
  have hBridge10 : (q11EdgeS005G017082P07LogY ^ 2) = N3.frac (29725686231058773426025) (859514857179326363451241) := hBridge9.trans hBridge8
  have hInt11 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (738765789711997796308404813803720583936584440081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29725686231058773426025 : Int) * (29725686231058773426025 : Int) * (738765789711997796308404813803720583936584440081 : Int) = (883616421907357146202483533439156716147300625 : Int) * 859514857179326363451241 * 859514857179326363451241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P07LogP1 * (q11EdgeS005G017082P07LogY ^ 2)) = N3.frac (883616421907357146202483533439156716147300625) (738765789711997796308404813803720583936584440081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (738765789711997796308404813803720583936584440081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (738765789711997796308404813803720583936584440081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (883616421907357146202483533439156716147300625 : Int) * 738765789711997796308404813803720583936584440081 = (883616421907357146202483533439156716147300625 : Int) * 738765789711997796308404813803720583936584440081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P07LogP1 * (q11EdgeS005G017082P07LogY ^ 2)) = q11EdgeS005G017082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P07LogY ^ 2) 1 q11EdgeS005G017082P07LogP1 q11EdgeS005G017082P07LogP2 q11EdgeS005G017082P07LogP1_exact hBridge19
theorem q11EdgeS005G017082P07LogP3_exact : (q11EdgeS005G017082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P07LogP3 := by
  have hBridge1 : q11EdgeS005G017082P07LogP3 = N3.frac (26266104506228946242878065952592155649054856447475059671286873765625) (634980172233280039589570487426049182965324176855834373715245454729590521) := by simp only [q11EdgeS005G017082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P07LogP2 = N3.frac (883616421907357146202483533439156716147300625) (738765789711997796308404813803720583936584440081) := by simp only [q11EdgeS005G017082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P07LogY = N3.frac (-172411386605) (927100241171) := by simp only [q11EdgeS005G017082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-172411386605 : Int) * (-172411386605 : Int) * (859514857179326363451241 : Int) = (29725686231058773426025 : Int) * 927100241171 * 927100241171 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) = N3.frac (29725686231058773426025) (859514857179326363451241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P07LogY ^ 2) = (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) := pow_two q11EdgeS005G017082P07LogY
  have hBridge10 : (q11EdgeS005G017082P07LogY ^ 2) = N3.frac (29725686231058773426025) (859514857179326363451241) := hBridge9.trans hBridge8
  have hInt11 : (738765789711997796308404813803720583936584440081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (634980172233280039589570487426049182965324176855834373715245454729590521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (883616421907357146202483533439156716147300625 : Int) * (29725686231058773426025 : Int) * (634980172233280039589570487426049182965324176855834373715245454729590521 : Int) = (26266104506228946242878065952592155649054856447475059671286873765625 : Int) * 738765789711997796308404813803720583936584440081 * 859514857179326363451241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P07LogP2 * (q11EdgeS005G017082P07LogY ^ 2)) = N3.frac (26266104506228946242878065952592155649054856447475059671286873765625) (634980172233280039589570487426049182965324176855834373715245454729590521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (634980172233280039589570487426049182965324176855834373715245454729590521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (634980172233280039589570487426049182965324176855834373715245454729590521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (26266104506228946242878065952592155649054856447475059671286873765625 : Int) * 634980172233280039589570487426049182965324176855834373715245454729590521 = (26266104506228946242878065952592155649054856447475059671286873765625 : Int) * 634980172233280039589570487426049182965324176855834373715245454729590521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P07LogP2 * (q11EdgeS005G017082P07LogY ^ 2)) = q11EdgeS005G017082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P07LogY ^ 2) 2 q11EdgeS005G017082P07LogP2 q11EdgeS005G017082P07LogP3 q11EdgeS005G017082P07LogP2_exact hBridge19
theorem q11EdgeS005G017082P07LogP4_exact : (q11EdgeS005G017082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P07LogP4 := by
  have hBridge1 : q11EdgeS005G017082P07LogP4 = N3.frac (780777981064360590015721473022598035628078560681425967453258279263497023501192474125390625) (545774892048791749019020801150232168158095453585796190461525156199145294004450187847840279286561) := by simp only [q11EdgeS005G017082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P07LogP3 = N3.frac (26266104506228946242878065952592155649054856447475059671286873765625) (634980172233280039589570487426049182965324176855834373715245454729590521) := by simp only [q11EdgeS005G017082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P07LogY = N3.frac (-172411386605) (927100241171) := by simp only [q11EdgeS005G017082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-172411386605 : Int) * (-172411386605 : Int) * (859514857179326363451241 : Int) = (29725686231058773426025 : Int) * 927100241171 * 927100241171 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) = N3.frac (29725686231058773426025) (859514857179326363451241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P07LogY ^ 2) = (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) := pow_two q11EdgeS005G017082P07LogY
  have hBridge10 : (q11EdgeS005G017082P07LogY ^ 2) = N3.frac (29725686231058773426025) (859514857179326363451241) := hBridge9.trans hBridge8
  have hInt11 : (634980172233280039589570487426049182965324176855834373715245454729590521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (545774892048791749019020801150232168158095453585796190461525156199145294004450187847840279286561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (26266104506228946242878065952592155649054856447475059671286873765625 : Int) * (29725686231058773426025 : Int) * (545774892048791749019020801150232168158095453585796190461525156199145294004450187847840279286561 : Int) = (780777981064360590015721473022598035628078560681425967453258279263497023501192474125390625 : Int) * 634980172233280039589570487426049182965324176855834373715245454729590521 * 859514857179326363451241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P07LogP3 * (q11EdgeS005G017082P07LogY ^ 2)) = N3.frac (780777981064360590015721473022598035628078560681425967453258279263497023501192474125390625) (545774892048791749019020801150232168158095453585796190461525156199145294004450187847840279286561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (545774892048791749019020801150232168158095453585796190461525156199145294004450187847840279286561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (545774892048791749019020801150232168158095453585796190461525156199145294004450187847840279286561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (780777981064360590015721473022598035628078560681425967453258279263497023501192474125390625 : Int) * 545774892048791749019020801150232168158095453585796190461525156199145294004450187847840279286561 = (780777981064360590015721473022598035628078560681425967453258279263497023501192474125390625 : Int) * 545774892048791749019020801150232168158095453585796190461525156199145294004450187847840279286561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P07LogP3 * (q11EdgeS005G017082P07LogY ^ 2)) = q11EdgeS005G017082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P07LogY ^ 2) 3 q11EdgeS005G017082P07LogP3 q11EdgeS005G017082P07LogP4 q11EdgeS005G017082P07LogP3_exact hBridge19
theorem q11EdgeS005G017082P07LogP5_exact : (q11EdgeS005G017082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P07LogP5 := by
  have hBridge1 : q11EdgeS005G017082P07LogP5 = N3.frac (23209161281238731312361402912060094739098920007034459047870272030679314425520392473983502891436279747472666015625) (469101628391379503834967005139645893241914683834373330365885848498639887372706662862501855023110641840787514373190072201) := by simp only [q11EdgeS005G017082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P07LogP4 = N3.frac (780777981064360590015721473022598035628078560681425967453258279263497023501192474125390625) (545774892048791749019020801150232168158095453585796190461525156199145294004450187847840279286561) := by simp only [q11EdgeS005G017082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P07LogY = N3.frac (-172411386605) (927100241171) := by simp only [q11EdgeS005G017082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-172411386605 : Int) * (-172411386605 : Int) * (859514857179326363451241 : Int) = (29725686231058773426025 : Int) * 927100241171 * 927100241171 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) = N3.frac (29725686231058773426025) (859514857179326363451241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P07LogY ^ 2) = (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) := pow_two q11EdgeS005G017082P07LogY
  have hBridge10 : (q11EdgeS005G017082P07LogY ^ 2) = N3.frac (29725686231058773426025) (859514857179326363451241) := hBridge9.trans hBridge8
  have hInt11 : (545774892048791749019020801150232168158095453585796190461525156199145294004450187847840279286561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (469101628391379503834967005139645893241914683834373330365885848498639887372706662862501855023110641840787514373190072201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (780777981064360590015721473022598035628078560681425967453258279263497023501192474125390625 : Int) * (29725686231058773426025 : Int) * (469101628391379503834967005139645893241914683834373330365885848498639887372706662862501855023110641840787514373190072201 : Int) = (23209161281238731312361402912060094739098920007034459047870272030679314425520392473983502891436279747472666015625 : Int) * 545774892048791749019020801150232168158095453585796190461525156199145294004450187847840279286561 * 859514857179326363451241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P07LogP4 * (q11EdgeS005G017082P07LogY ^ 2)) = N3.frac (23209161281238731312361402912060094739098920007034459047870272030679314425520392473983502891436279747472666015625) (469101628391379503834967005139645893241914683834373330365885848498639887372706662862501855023110641840787514373190072201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (469101628391379503834967005139645893241914683834373330365885848498639887372706662862501855023110641840787514373190072201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (469101628391379503834967005139645893241914683834373330365885848498639887372706662862501855023110641840787514373190072201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23209161281238731312361402912060094739098920007034459047870272030679314425520392473983502891436279747472666015625 : Int) * 469101628391379503834967005139645893241914683834373330365885848498639887372706662862501855023110641840787514373190072201 = (23209161281238731312361402912060094739098920007034459047870272030679314425520392473983502891436279747472666015625 : Int) * 469101628391379503834967005139645893241914683834373330365885848498639887372706662862501855023110641840787514373190072201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P07LogP4 * (q11EdgeS005G017082P07LogY ^ 2)) = q11EdgeS005G017082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P07LogY ^ 2) 4 q11EdgeS005G017082P07LogP4 q11EdgeS005G017082P07LogP5 q11EdgeS005G017082P07LogP4_exact hBridge19
theorem q11EdgeS005G017082P07LogP6_exact : (q11EdgeS005G017082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P07LogP6 := by
  have hBridge1 : q11EdgeS005G017082P07LogP6 = N3.frac (689908245932140555919435093434019986112705487358577564512001547435064401762202962790493475780314744847572589023264983776153867431640625) (403199819129405983379924131894744668907150917391279396654736020317450351941710870644862365317370829015748609094245428684895389385785396333051441) := by simp only [q11EdgeS005G017082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P07LogP5 = N3.frac (23209161281238731312361402912060094739098920007034459047870272030679314425520392473983502891436279747472666015625) (469101628391379503834967005139645893241914683834373330365885848498639887372706662862501855023110641840787514373190072201) := by simp only [q11EdgeS005G017082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P07LogY = N3.frac (-172411386605) (927100241171) := by simp only [q11EdgeS005G017082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-172411386605 : Int) * (-172411386605 : Int) * (859514857179326363451241 : Int) = (29725686231058773426025 : Int) * 927100241171 * 927100241171 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) = N3.frac (29725686231058773426025) (859514857179326363451241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P07LogY ^ 2) = (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) := pow_two q11EdgeS005G017082P07LogY
  have hBridge10 : (q11EdgeS005G017082P07LogY ^ 2) = N3.frac (29725686231058773426025) (859514857179326363451241) := hBridge9.trans hBridge8
  have hInt11 : (469101628391379503834967005139645893241914683834373330365885848498639887372706662862501855023110641840787514373190072201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (403199819129405983379924131894744668907150917391279396654736020317450351941710870644862365317370829015748609094245428684895389385785396333051441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23209161281238731312361402912060094739098920007034459047870272030679314425520392473983502891436279747472666015625 : Int) * (29725686231058773426025 : Int) * (403199819129405983379924131894744668907150917391279396654736020317450351941710870644862365317370829015748609094245428684895389385785396333051441 : Int) = (689908245932140555919435093434019986112705487358577564512001547435064401762202962790493475780314744847572589023264983776153867431640625 : Int) * 469101628391379503834967005139645893241914683834373330365885848498639887372706662862501855023110641840787514373190072201 * 859514857179326363451241 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P07LogP5 * (q11EdgeS005G017082P07LogY ^ 2)) = N3.frac (689908245932140555919435093434019986112705487358577564512001547435064401762202962790493475780314744847572589023264983776153867431640625) (403199819129405983379924131894744668907150917391279396654736020317450351941710870644862365317370829015748609094245428684895389385785396333051441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (403199819129405983379924131894744668907150917391279396654736020317450351941710870644862365317370829015748609094245428684895389385785396333051441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (403199819129405983379924131894744668907150917391279396654736020317450351941710870644862365317370829015748609094245428684895389385785396333051441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (689908245932140555919435093434019986112705487358577564512001547435064401762202962790493475780314744847572589023264983776153867431640625 : Int) * 403199819129405983379924131894744668907150917391279396654736020317450351941710870644862365317370829015748609094245428684895389385785396333051441 = (689908245932140555919435093434019986112705487358577564512001547435064401762202962790493475780314744847572589023264983776153867431640625 : Int) * 403199819129405983379924131894744668907150917391279396654736020317450351941710870644862365317370829015748609094245428684895389385785396333051441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P07LogP5 * (q11EdgeS005G017082P07LogY ^ 2)) = q11EdgeS005G017082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P07LogY ^ 2) 5 q11EdgeS005G017082P07LogP5 q11EdgeS005G017082P07LogP6 q11EdgeS005G017082P07LogP5_exact hBridge19
def q11EdgeS005G017082P07LogPositive : QI := ⟨((348359748585 : Rat) / 1099511627776), ((348359750037 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G017082P07LogPositive_exact : logPos q11EdgeS005G017082P07LogArgument q11EdgeS005G017082P07LogK = q11EdgeS005G017082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G017082P07LogArgument q11EdgeS005G017082P07LogK q11EdgeS005G017082P07LogDown q11EdgeS005G017082P07LogUp q11EdgeS005G017082P07LogY q11EdgeS005G017082P07LogH0 q11EdgeS005G017082P07LogP6 q11EdgeS005G017082P07LogPositive
    q11EdgeS005G017082P07LogDown_exact q11EdgeS005G017082P07LogUp_exact q11EdgeS005G017082P07LogY_exact q11EdgeS005G017082P07LogH0_exact q11EdgeS005G017082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P07LogDown = N3.frac (377344427283) (549755813888) := by simp only [q11EdgeS005G017082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P07LogUp = N3.frac (754688854567) (1099511627776) := by simp only [q11EdgeS005G017082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P07LogY = N3.frac (-172411386605) (927100241171) := by simp only [q11EdgeS005G017082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G017082P07LogH0 = N3.frac (328914804361191024556751388435316780491744398208772015183463196379710043029705726301155274017074286809731285035802758687068) (325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293) := by simp only [q11EdgeS005G017082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082P07LogP6 = N3.frac (689908245932140555919435093434019986112705487358577564512001547435064401762202962790493475780314744847572589023264983776153867431640625) (403199819129405983379924131894744668907150917391279396654736020317450351941710870644862365317370829015748609094245428684895389385785396333051441) := by simp only [q11EdgeS005G017082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (377344427283 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G017082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (927100241171 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-172411386605 : Int) * 1 < (0 : Int) * 927100241171 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G017082P07LogY) = N3.frac (172411386605) (927100241171) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-172411386605) (927100241171))
  have hInt18 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (301388633341042233836469471284520759781576343943057034614091216875202490439160620919084792890022002403643020616245450370079811931648103 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-172411386605 : Int) * (328914804361191024556751388435316780491744398208772015183463196379710043029705726301155274017074286809731285035802758687068 : Int) * (301388633341042233836469471284520759781576343943057034614091216875202490439160620919084792890022002403643020616245450370079811931648103 : Int) = (-56708657494825245793110112394391927477006065450415661412101003153811224606595779476690798606692506234157232660471240694521603161924140 : Int) * 927100241171 * 325087428475225996157632134561774604016646875897220717943558893009557441949285717363713785531015674795665747460620720035293 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogH0) = N3.frac (-56708657494825245793110112394391927477006065450415661412101003153811224606595779476690798606692506234157232660471240694521603161924140) (301388633341042233836469471284520759781576343943057034614091216875202490439160620919084792890022002403643020616245450370079811931648103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (301388633341042233836469471284520759781576343943057034614091216875202490439160620919084792890022002403643020616245450370079811931648103 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (301388633341042233836469471284520759781576343943057034614091216875202490439160620919084792890022002403643020616245450370079811931648103 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-56708657494825245793110112394391927477006065450415661412101003153811224606595779476690798606692506234157232660471240694521603161924140 : Int) * (301388633341042233836469471284520759781576343943057034614091216875202490439160620919084792890022002403643020616245450370079811931648103 : Int) = (-113417314989650491586220224788783854954012130900831322824202006307622449213191558953381597213385012468314465320942481389043206323848280 : Int) * 1 * 301388633341042233836469471284520759781576343943057034614091216875202490439160620919084792890022002403643020616245450370079811931648103 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogH0)) = N3.frac (-113417314989650491586220224788783854954012130900831322824202006307622449213191558953381597213385012468314465320942481389043206323848280) (301388633341042233836469471284520759781576343943057034614091216875202490439160620919084792890022002403643020616245450370079811931648103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (403199819129405983379924131894744668907150917391279396654736020317450351941710870644862365317370829015748609094245428684895389385785396333051441 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (373806649554975866449498080399300595731286160519949026810849135055648977264978976309204283177836001536140740048382740802030796864467594499621809989449077411 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (172411386605 : Int) * (689908245932140555919435093434019986112705487358577564512001547435064401762202962790493475780314744847572589023264983776153867431640625 : Int) * (373806649554975866449498080399300595731286160519949026810849135055648977264978976309204283177836001536140740048382740802030796864467594499621809989449077411 : Int) = (118948037311383703981825345127257116884974396883484656737958026957185134705296218294148200271490049522496769441890918457189517217722510206298828125 : Int) * 927100241171 * 403199819129405983379924131894744668907150917391279396654736020317450351941710870644862365317370829015748609094245428684895389385785396333051441 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G017082P07LogY) * q11EdgeS005G017082P07LogP6) = N3.frac (118948037311383703981825345127257116884974396883484656737958026957185134705296218294148200271490049522496769441890918457189517217722510206298828125) (373806649554975866449498080399300595731286160519949026810849135055648977264978976309204283177836001536140740048382740802030796864467594499621809989449077411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (927100241171 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-172411386605 : Int) * (-172411386605 : Int) * (859514857179326363451241 : Int) = (29725686231058773426025 : Int) * 927100241171 * 927100241171 := by decide +kernel
  have hBridge37 : (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) = N3.frac (29725686231058773426025) (859514857179326363451241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G017082P07LogY ^ 2) = (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogY) := pow_two q11EdgeS005G017082P07LogY
  have hBridge39 : (q11EdgeS005G017082P07LogY ^ 2) = N3.frac (29725686231058773426025) (859514857179326363451241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 859514857179326363451241 - (29725686231058773426025 : Int) * 1) * (859514857179326363451241 : Int) = (829789170948267590025216 : Int) * 1 * 859514857179326363451241 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G017082P07LogY ^ 2)) = N3.frac (829789170948267590025216) (859514857179326363451241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (373806649554975866449498080399300595731286160519949026810849135055648977264978976309204283177836001536140740048382740802030796864467594499621809989449077411 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (859514857179326363451241 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (360878822789747236867840550150323803346162676916448233139443061601851735317010891233186142961892142038705466749262294331258831825797709617682011396176347136 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (829789170948267590025216 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (118948037311383703981825345127257116884974396883484656737958026957185134705296218294148200271490049522496769441890918457189517217722510206298828125 : Int) * 859514857179326363451241 * (360878822789747236867840550150323803346162676916448233139443061601851735317010891233186142961892142038705466749262294331258831825797709617682011396176347136 : Int) = (118948037311383703981825345127257116884974396883484656737958026957185134705296218294148200271490049522496769441890918457189517217722510206298828125 : Int) * 373806649554975866449498080399300595731286160519949026810849135055648977264978976309204283177836001536140740048382740802030796864467594499621809989449077411 * (829789170948267590025216 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G017082P07LogY) * q11EdgeS005G017082P07LogP6) / ((1 : Rat) - (q11EdgeS005G017082P07LogY ^ 2))) = N3.frac (118948037311383703981825345127257116884974396883484656737958026957185134705296218294148200271490049522496769441890918457189517217722510206298828125) (360878822789747236867840550150323803346162676916448233139443061601851735317010891233186142961892142038705466749262294331258831825797709617682011396176347136) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (360878822789747236867840550150323803346162676916448233139443061601851735317010891233186142961892142038705466749262294331258831825797709617682011396176347136 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (180439411394873618433920275075161901673081338458224116569721530800925867658505445616593071480946071019352733374631147165629415912898854808841005698088173568 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (118948037311383703981825345127257116884974396883484656737958026957185134705296218294148200271490049522496769441890918457189517217722510206298828125 : Int) * (180439411394873618433920275075161901673081338458224116569721530800925867658505445616593071480946071019352733374631147165629415912898854808841005698088173568 : Int) = (118948037311383703981825345127257116884974396883484656737958026957185134705296218294148200271490049522496769441890918457189517217722510206298828125 : Int) * 1 * 360878822789747236867840550150323803346162676916448233139443061601851735317010891233186142961892142038705466749262294331258831825797709617682011396176347136 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G017082P07LogY) * q11EdgeS005G017082P07LogP6) / ((1 : Rat) - (q11EdgeS005G017082P07LogY ^ 2)))) = N3.frac (118948037311383703981825345127257116884974396883484656737958026957185134705296218294148200271490049522496769441890918457189517217722510206298828125) (180439411394873618433920275075161901673081338458224116569721530800925867658505445616593071480946071019352733374631147165629415912898854808841005698088173568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G017082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G017082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G017082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G017082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((754688854567 : Int) * 549755813888 - (377344427283 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G017082P07LogUp - q11EdgeS005G017082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (754688854566 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (377344427283 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (754688854566 : Int) = (1 : Int) * 1099511627776 * (377344427283 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082P07LogUp - q11EdgeS005G017082P07LogDown) / q11EdgeS005G017082P07LogDown) = N3.frac (1) (754688854566) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (301388633341042233836469471284520759781576343943057034614091216875202490439160620919084792890022002403643020616245450370079811931648103 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (180439411394873618433920275075161901673081338458224116569721530800925867658505445616593071480946071019352733374631147165629415912898854808841005698088173568 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (13893834677405268619411861180787466428827263061283256975868557871671291809704919312477666504032847468490160469846598331753465025293211820280757438752789364736 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-113417314989650491586220224788783854954012130900831322824202006307622449213191558953381597213385012468314465320942481389043206323848280 : Int) * 180439411394873618433920275075161901673081338458224116569721530800925867658505445616593071480946071019352733374631147165629415912898854808841005698088173568 - (118948037311383703981825345127257116884974396883484656737958026957185134705296218294148200271490049522496769441890918457189517217722510206298828125 : Int) * 301388633341042233836469471284520759781576343943057034614091216875202490439160620919084792890022002403643020616245450370079811931648103) * (13893834677405268619411861180787466428827263061283256975868557871671291809704919312477666504032847468490160469846598331753465025293211820280757438752789364736 : Int) = (-5228469996739032426075897505392648067979162923840628202412366130497778611081610544045372572060244214070183999256688531246952398011679200454748924324307444985 : Int) * 301388633341042233836469471284520759781576343943057034614091216875202490439160620919084792890022002403643020616245450370079811931648103 * 180439411394873618433920275075161901673081338458224116569721530800925867658505445616593071480946071019352733374631147165629415912898854808841005698088173568 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082P07LogY) * q11EdgeS005G017082P07LogP6) / ((1 : Rat) - (q11EdgeS005G017082P07LogY ^ 2))))) = N3.frac (-5228469996739032426075897505392648067979162923840628202412366130497778611081610544045372572060244214070183999256688531246952398011679200454748924324307444985) (13893834677405268619411861180787466428827263061283256975868557871671291809704919312477666504032847468490160469846598331753465025293211820280757438752789364736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G017082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13893834677405268619411861180787466428827263061283256975868557871671291809704919312477666504032847468490160469846598331753465025293211820280757438752789364736 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (6625096644117960271554880705255253996289855509416225898679999290309568314411601692427476169601844534154014811442660489918453705450635824337366790176768000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-5228469996739032426075897505392648067979162923840628202412366130497778611081610544045372572060244214070183999256688531246952398011679200454748924324307444985 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 13893834677405268619411861180787466428827263061283256975868557871671291809704919312477666504032847468490160469846598331753465025293211820280757438752789364736) * (6625096644117960271554880705255253996289855509416225898679999290309568314411601692427476169601844534154014811442660489918453705450635824337366790176768000000000000000000000 : Int) = (2099038284812177082080967353069414848300463695245366275273208985019789950154782953656854489366010911744460602874872301630450220536017053444490493043919439396526771492446131 : Int) * 13893834677405268619411861180787466428827263061283256975868557871671291809704919312477666504032847468490160469846598331753465025293211820280757438752789364736 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082P07LogY) * q11EdgeS005G017082P07LogP6) / ((1 : Rat) - (q11EdgeS005G017082P07LogY ^ 2))))) + ((q11EdgeS005G017082P07LogK : Rat) * L2.lo)) = N3.frac (2099038284812177082080967353069414848300463695245366275273208985019789950154782953656854489366010911744460602874872301630450220536017053444490493043919439396526771492446131) (6625096644117960271554880705255253996289855509416225898679999290309568314411601692427476169601844534154014811442660489918453705450635824337366790176768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (301388633341042233836469471284520759781576343943057034614091216875202490439160620919084792890022002403643020616245450370079811931648103 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (180439411394873618433920275075161901673081338458224116569721530800925867658505445616593071480946071019352733374631147165629415912898854808841005698088173568 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (13893834677405268619411861180787466428827263061283256975868557871671291809704919312477666504032847468490160469846598331753465025293211820280757438752789364736 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-113417314989650491586220224788783854954012130900831322824202006307622449213191558953381597213385012468314465320942481389043206323848280 : Int) * 180439411394873618433920275075161901673081338458224116569721530800925867658505445616593071480946071019352733374631147165629415912898854808841005698088173568 + (118948037311383703981825345127257116884974396883484656737958026957185134705296218294148200271490049522496769441890918457189517217722510206298828125 : Int) * 301388633341042233836469471284520759781576343943057034614091216875202490439160620919084792890022002403643020616245450370079811931648103) * (13893834677405268619411861180787466428827263061283256975868557871671291809704919312477666504032847468490160469846598331753465025293211820280757438752789364736 : Int) = (-5228469978421034680122807092191544918381566923554571082355728992852242459675099799429754954761421372260716372792186037195750955604493548925482352554287913735 : Int) * 301388633341042233836469471284520759781576343943057034614091216875202490439160620919084792890022002403643020616245450370079811931648103 * 180439411394873618433920275075161901673081338458224116569721530800925867658505445616593071480946071019352733374631147165629415912898854808841005698088173568 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082P07LogY) * q11EdgeS005G017082P07LogP6) / ((1 : Rat) - (q11EdgeS005G017082P07LogY ^ 2))))) = N3.frac (-5228469978421034680122807092191544918381566923554571082355728992852242459675099799429754954761421372260716372792186037195750955604493548925482352554287913735) (13893834677405268619411861180787466428827263061283256975868557871671291809704919312477666504032847468490160469846598331753465025293211820280757438752789364736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13893834677405268619411861180787466428827263061283256975868557871671291809704919312477666504032847468490160469846598331753465025293211820280757438752789364736 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (754688854566 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (4631278225801756206470620393595822142942421020427752325289519290557097269901639770825888834677615822830053489948866110584488341764403940093585812917596454912 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-5228469978421034680122807092191544918381566923554571082355728992852242459675099799429754954761421372260716372792186037195750955604493548925482352554287913735 : Int) * 754688854566 + (1 : Int) * 13893834677405268619411861180787466428827263061283256975868557871671291809704919312477666504032847468490160469846598331753465025293211820280757438752789364736) * (4631278225801756206470620393595822142942421020427752325289519290557097269901639770825888834677615822830053489948866110584488341764403940093585812917596454912 : Int) = (-1742823326134208221025417301621739051057467242847458781523316229499226245635155515911541085450068942645892940500890076802469030353980059352494073951800554413 : Int) * 13893834677405268619411861180787466428827263061283256975868557871671291809704919312477666504032847468490160469846598331753465025293211820280757438752789364736 * 754688854566 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082P07LogY) * q11EdgeS005G017082P07LogP6) / ((1 : Rat) - (q11EdgeS005G017082P07LogY ^ 2))))) + ((q11EdgeS005G017082P07LogUp - q11EdgeS005G017082P07LogDown) / q11EdgeS005G017082P07LogDown)) = N3.frac (-1742823326134208221025417301621739051057467242847458781523316229499226245635155515911541085450068942645892940500890076802469030353980059352494073951800554413) (4631278225801756206470620393595822142942421020427752325289519290557097269901639770825888834677615822830053489948866110584488341764403940093585812917596454912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G017082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4631278225801756206470620393595822142942421020427752325289519290557097269901639770825888834677615822830053489948866110584488341764403940093585812917596454912 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2208365548039320090518293568418417998763285169805408632893333096769856104803867230809158723200614844718004937147553496639484568483545274779122263392256000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1742823326134208221025417301621739051057467242847458781523316229499226245635155515911541085450068942645892940500890076802469030353980059352494073951800554413 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4631278225801756206470620393595822142942421020427752325289519290557097269901639770825888834677615822830053489948866110584488341764403940093585812917596454912) * (2208365548039320090518293568418417998763285169805408632893333096769856104803867230809158723200614844718004937147553496639484568483545274779122263392256000000000000000000000 : Int) = (699679431185219217150021279911846426545649702690482091775418198015468226226014444829591165161554149155887267827716723349402333627881186230061895682373163499130514355926383 : Int) * 4631278225801756206470620393595822142942421020427752325289519290557097269901639770825888834677615822830053489948866110584488341764403940093585812917596454912 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082P07LogY) * q11EdgeS005G017082P07LogP6) / ((1 : Rat) - (q11EdgeS005G017082P07LogY ^ 2))))) + ((q11EdgeS005G017082P07LogUp - q11EdgeS005G017082P07LogDown) / q11EdgeS005G017082P07LogDown)) + ((q11EdgeS005G017082P07LogK : Rat) * L2.hi)) = N3.frac (699679431185219217150021279911846426545649702690482091775418198015468226226014444829591165161554149155887267827716723349402333627881186230061895682373163499130514355926383) (2208365548039320090518293568418417998763285169805408632893333096769856104803867230809158723200614844718004937147553496639484568483545274779122263392256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6625096644117960271554880705255253996289855509416225898679999290309568314411601692427476169601844534154014811442660489918453705450635824337366790176768000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (348359748585 : Int) * 6625096644117960271554880705255253996289855509416225898679999290309568314411601692427476169601844534154014811442660489918453705450635824337366790176768000000000000000000000 ≤ (2099038284812177082080967353069414848300463695245366275273208985019789950154782953656854489366010911744460602874872301630450220536017053444490493043919439396526771492446131 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2099038284812177082080967353069414848300463695245366275273208985019789950154782953656854489366010911744460602874872301630450220536017053444490493043919439396526771492446131 : Int) * 1099511627776 < ((348359748585 : Int)+1) * 6625096644117960271554880705255253996289855509416225898679999290309568314411601692427476169601844534154014811442660489918453705450635824337366790176768000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082P07LogY) * q11EdgeS005G017082P07LogP6) / ((1 : Rat) - (q11EdgeS005G017082P07LogY ^ 2))))) + ((q11EdgeS005G017082P07LogK : Rat) * L2.lo))) = N3.frac (348359748585) 1099511627776 := root129_rdn_cert (348359748585 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2208365548039320090518293568418417998763285169805408632893333096769856104803867230809158723200614844718004937147553496639484568483545274779122263392256000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((348359750037 : Int)-1) * 2208365548039320090518293568418417998763285169805408632893333096769856104803867230809158723200614844718004937147553496639484568483545274779122263392256000000000000000000000 < (699679431185219217150021279911846426545649702690482091775418198015468226226014444829591165161554149155887267827716723349402333627881186230061895682373163499130514355926383 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (699679431185219217150021279911846426545649702690482091775418198015468226226014444829591165161554149155887267827716723349402333627881186230061895682373163499130514355926383 : Int) * 1099511627776 ≤ (348359750037 : Int) * 2208365548039320090518293568418417998763285169805408632893333096769856104803867230809158723200614844718004937147553496639484568483545274779122263392256000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082P07LogY) * q11EdgeS005G017082P07LogP6) / ((1 : Rat) - (q11EdgeS005G017082P07LogY ^ 2))))) + ((q11EdgeS005G017082P07LogUp - q11EdgeS005G017082P07LogDown) / q11EdgeS005G017082P07LogDown)) + ((q11EdgeS005G017082P07LogK : Rat) * L2.hi))) = N3.frac (348359750037) 1099511627776 := root129_rup_cert (348359750037 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G017082P07LogPositive.lo = N3.frac (348359748585) (1099511627776) := by simp only [q11EdgeS005G017082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G017082P07LogPositive.hi = N3.frac (348359750037) (1099511627776) := by simp only [q11EdgeS005G017082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (348359748585 : Int) * 1099511627776 = (348359748585 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G017082P07LogY) * q11EdgeS005G017082P07LogP6) / ((1 : Rat) - (q11EdgeS005G017082P07LogY ^ 2))))) + ((q11EdgeS005G017082P07LogK : Rat) * L2.lo))) = q11EdgeS005G017082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (348359750037 : Int) * 1099511627776 = (348359750037 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G017082P07LogY * q11EdgeS005G017082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G017082P07LogY) * q11EdgeS005G017082P07LogP6) / ((1 : Rat) - (q11EdgeS005G017082P07LogY ^ 2))))) + ((q11EdgeS005G017082P07LogUp - q11EdgeS005G017082P07LogDown) / q11EdgeS005G017082P07LogDown)) + ((q11EdgeS005G017082P07LogK : Rat) * L2.hi))) = q11EdgeS005G017082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G017082P07LogValue : QI := ⟨((348359748585 : Rat) / 1099511627776), ((348359750037 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G017082P07LogValue_exact : logI q11EdgeS005G017082P07LogArgument = q11EdgeS005G017082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G017082P07LogArgument q11EdgeS005G017082P07LogK q11EdgeS005G017082P07LogPositive q11EdgeS005G017082P07LogValue q11EdgeS005G017082P07LogK_exact q11EdgeS005G017082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P07LogArgument = N3.frac (442546772811095371766518374430617543955049) (322374790349837744734053065670128812890625) := by simp only [q11EdgeS005G017082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (322374790349837744734053065670128812890625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 322374790349837744734053065670128812890625 < (442546772811095371766518374430617543955049 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G017082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P07LogPositive.lo = N3.frac (348359748585) (1099511627776) := by simp only [q11EdgeS005G017082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G017082P07LogPositive.hi = N3.frac (348359750037) (1099511627776) := by simp only [q11EdgeS005G017082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G017082P07LogValue.lo = N3.frac (348359748585) (1099511627776) := by simp only [q11EdgeS005G017082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G017082P07LogValue.hi = N3.frac (348359750037) (1099511627776) := by simp only [q11EdgeS005G017082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (348359748585 : Int) * 1099511627776 = (348359748585 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082P07LogPositive.lo = q11EdgeS005G017082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (348359750037 : Int) * 1099511627776 = (348359750037 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G017082P07LogPositive.hi = q11EdgeS005G017082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G017082P07AtanMagnitude : Rat := ((324565049349536592493 : Rat) / 580692949459375000000)
def q11EdgeS005G017082P07AtanReduced : Rat := ((324565049349536592493 : Rat) / 580692949459375000000)
def q11EdgeS005G017082P07AtanRatio : Rat := ((68437149239698184986 : Rat) / 1485950948268286592493)
def q11EdgeS005G017082P07AtanDown : Rat := ((50639249867 : Rat) / 1099511627776)
def q11EdgeS005G017082P07AtanUp : Rat := ((12659812467 : Rat) / 274877906944)
def q11EdgeS005G017082P07AtanIndex : Nat := 2
theorem q11EdgeS005G017082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G017082P07AtanArgument = q11EdgeS005G017082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G017082P07AtanArgument = N3.frac (-324565049349536592493) (580692949459375000000) := by simp only [q11EdgeS005G017082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (580692949459375000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-324565049349536592493 : Int) * 1 < (0 : Int) * 580692949459375000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G017082P07AtanArgument) = N3.frac (324565049349536592493) (580692949459375000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-324565049349536592493) (580692949459375000000))
  have hBridge8 : q11EdgeS005G017082P07AtanMagnitude = N3.frac (324565049349536592493) (580692949459375000000) := by simp only [q11EdgeS005G017082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (580692949459375000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (580692949459375000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (324565049349536592493 : Int) * 580692949459375000000 = (324565049349536592493 : Int) * 580692949459375000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G017082P07AtanArgument) = q11EdgeS005G017082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G017082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082P07AtanMagnitude = q11EdgeS005G017082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G017082P07AtanMagnitude = N3.frac (324565049349536592493) (580692949459375000000) := by simp only [q11EdgeS005G017082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (580692949459375000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (324565049349536592493 : Int) * 1 ≤ (1 : Int) * 580692949459375000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082P07AtanReduced = N3.frac (324565049349536592493) (580692949459375000000) := by simp only [q11EdgeS005G017082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (580692949459375000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (580692949459375000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (324565049349536592493 : Int) * 580692949459375000000 = (324565049349536592493 : Int) * 580692949459375000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082P07AtanMagnitude = q11EdgeS005G017082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082P07AtanIndex_exact : atIdx q11EdgeS005G017082P07AtanReduced = q11EdgeS005G017082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G017082P07AtanReduced = N3.frac (324565049349536592493) (580692949459375000000) := by simp only [q11EdgeS005G017082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (580692949459375000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 580692949459375000000 ≤ (324565049349536592493 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (580692949459375000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 580692949459375000000 ≤ (324565049349536592493 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (580692949459375000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (324565049349536592493 : Int) * 8 < (5 : Int) * 580692949459375000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G017082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G017082P07AtanIndex]
theorem q11EdgeS005G017082P07AtanRatio_exact : (q11EdgeS005G017082P07AtanReduced - (q11EdgeS005G017082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082P07AtanReduced * ((q11EdgeS005G017082P07AtanIndex : Rat) / 4)) = q11EdgeS005G017082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G017082P07AtanReduced = N3.frac (324565049349536592493) (580692949459375000000) := by simp only [q11EdgeS005G017082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G017082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G017082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G017082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G017082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (580692949459375000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (580692949459375000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((324565049349536592493 : Int) * 2 - (1 : Int) * 580692949459375000000) * (580692949459375000000 : Int) = (34218574619849092493 : Int) * 580692949459375000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G017082P07AtanReduced - ((q11EdgeS005G017082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (34218574619849092493) (580692949459375000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (580692949459375000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (324565049349536592493 : Int) * (1 : Int) * (1161385898918750000000 : Int) = (324565049349536592493 : Int) * 580692949459375000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P07AtanReduced * ((q11EdgeS005G017082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (324565049349536592493) (1161385898918750000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1161385898918750000000 + (324565049349536592493 : Int) * 1) * (1161385898918750000000 : Int) = (1485950948268286592493 : Int) * 1 * 1161385898918750000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G017082P07AtanReduced * ((q11EdgeS005G017082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1485950948268286592493) (1161385898918750000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (580692949459375000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1485950948268286592493 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1485950948268286592493 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (34218574619849092493 : Int) * 1161385898918750000000 * (1485950948268286592493 : Int) = (68437149239698184986 : Int) * 580692949459375000000 * (1485950948268286592493 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G017082P07AtanReduced - ((q11EdgeS005G017082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P07AtanReduced * ((q11EdgeS005G017082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (68437149239698184986) (1485950948268286592493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G017082P07AtanRatio = N3.frac (68437149239698184986) (1485950948268286592493) := by simp only [q11EdgeS005G017082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1485950948268286592493 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1485950948268286592493 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (68437149239698184986 : Int) * 1485950948268286592493 = (68437149239698184986 : Int) * 1485950948268286592493 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082P07AtanReduced - ((q11EdgeS005G017082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P07AtanReduced * ((q11EdgeS005G017082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082P07AtanDown_exact : rdn q11EdgeS005G017082P07AtanRatio = q11EdgeS005G017082P07AtanDown := by
  have hBridge1 : q11EdgeS005G017082P07AtanRatio = N3.frac (68437149239698184986) (1485950948268286592493) := by simp only [q11EdgeS005G017082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1485950948268286592493 : Nat) := by decide +kernel
  have hInt3 : (50639249867 : Int) * 1485950948268286592493 ≤ (68437149239698184986 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (68437149239698184986 : Int) * 1099511627776 < ((50639249867 : Int)+1) * 1485950948268286592493 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G017082P07AtanRatio) = N3.frac (50639249867) 1099511627776 := root129_rdn_cert (50639249867 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P07AtanDown = N3.frac (50639249867) (1099511627776) := by simp only [q11EdgeS005G017082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (50639249867 : Int) * 1099511627776 = (50639249867 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G017082P07AtanRatio) = q11EdgeS005G017082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G017082P07AtanUp_exact : rup q11EdgeS005G017082P07AtanRatio = q11EdgeS005G017082P07AtanUp := by
  have hBridge1 : q11EdgeS005G017082P07AtanRatio = N3.frac (68437149239698184986) (1485950948268286592493) := by simp only [q11EdgeS005G017082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1485950948268286592493 : Nat) := by decide +kernel
  have hInt3 : ((50639249868 : Int)-1) * 1485950948268286592493 < (68437149239698184986 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (68437149239698184986 : Int) * 1099511627776 ≤ (50639249868 : Int) * 1485950948268286592493 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G017082P07AtanRatio) = N3.frac (50639249868) 1099511627776 := root129_rup_cert (50639249868 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P07AtanUp = N3.frac (12659812467) (274877906944) := by simp only [q11EdgeS005G017082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (50639249868 : Int) * 274877906944 = (12659812467 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G017082P07AtanRatio) = q11EdgeS005G017082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G017082P07AtanH0 : Rat := ((8941177489167002986784111573406760575870137742843846744221548341327447479945565488700975469526399461359035313448864085428093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G017082P07AtanH1 : Rat := ((2463929941635267024334534795948714269570050432781931047957164283088955727539078278091286098002796123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G017082P07AtanH2 : Rat := ((1222572921191538205836690549867654168204137126042100735475206054456839212813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G017082P07AtanH3 : Rat := ((144450369508441150045479370337105964202088852360719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G017082P07AtanH4 : Rat := ((13275105013117088786108735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G017082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P07AtanP1 : Rat := ((2564333627092459517689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G017082P07AtanP2 : Rat := ((6575806951037169229700756818417282503900721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G017082P07AtanP3 : Rat := ((16862562889812951521720208162106974071940517622497785924799353769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G017082P07AtanP4 : Rat := ((43241237057308751759060486224654569838167278431872012827683426359793211236580624319841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G017082P07AtanP5 : Rat := ((110884958263133422179748687592853352787341690161787944401716625276421163008683376732733019391482002533167449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G017082P07AtanP6 : Rat := ((284346027212896918643091409368067116150340435422912072729329328438562425354325922987471986370440756092841582521648061560014505361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G017082P07AtanH6_exact : hsum (-q11EdgeS005G017082P07AtanDown ^ 2) 6 0 = q11EdgeS005G017082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G017082P07AtanDown = N3.frac (50639249867) (1099511627776) := by simp only [q11EdgeS005G017082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50639249867 : Int) * (50639249867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2564333627092459517689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P07AtanDown ^ 2) = (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) := pow_two q11EdgeS005G017082P07AtanDown
  have hBridge8 : (q11EdgeS005G017082P07AtanDown ^ 2) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P07AtanDown ^ 2)) = N3.frac (-2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G017082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G017082P07AtanH5_exact : hsum (-q11EdgeS005G017082P07AtanDown ^ 2) 5 1 = q11EdgeS005G017082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G017082P07AtanDown = N3.frac (50639249867) (1099511627776) := by simp only [q11EdgeS005G017082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50639249867 : Int) * (50639249867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2564333627092459517689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P07AtanDown ^ 2) = (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) := pow_two q11EdgeS005G017082P07AtanDown
  have hBridge8 : (q11EdgeS005G017082P07AtanDown ^ 2) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P07AtanDown ^ 2)) = N3.frac (-2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2564333627092459517689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH6)) = q11EdgeS005G017082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P07AtanDown ^ 2) 5 0 q11EdgeS005G017082P07AtanH6 q11EdgeS005G017082P07AtanH5 q11EdgeS005G017082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9b457bdb1d2022d9 : q11EdgeS005G017082P07AtanH4 = N3.frac (13275105013117088786108735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P07AtanH4_exact : hsum (-q11EdgeS005G017082P07AtanDown ^ 2) 4 2 = q11EdgeS005G017082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G017082P07AtanDown = N3.frac (50639249867) (1099511627776) := by simp only [q11EdgeS005G017082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50639249867 : Int) * (50639249867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2564333627092459517689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P07AtanDown ^ 2) = (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) := pow_two q11EdgeS005G017082P07AtanDown
  have hBridge8 : (q11EdgeS005G017082P07AtanDown ^ 2) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P07AtanDown ^ 2)) = N3.frac (-2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P07AtanH4 = N3.frac (13275105013117088786108735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b457bdb1d2022d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2564333627092459517689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2564333627092459517689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH5) = N3.frac (-2564333627092459517689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2564333627092459517689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13275105013117088786108735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH5)) = N3.frac (13275105013117088786108735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13275105013117088786108735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13275105013117088786108735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH5)) = q11EdgeS005G017082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P07AtanDown ^ 2) 4 1 q11EdgeS005G017082P07AtanH5 q11EdgeS005G017082P07AtanH4 q11EdgeS005G017082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_270e6a2c71b33dac : q11EdgeS005G017082P07AtanH3 = N3.frac (144450369508441150045479370337105964202088852360719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P07AtanH3_exact : hsum (-q11EdgeS005G017082P07AtanDown ^ 2) 3 3 = q11EdgeS005G017082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G017082P07AtanDown = N3.frac (50639249867) (1099511627776) := by simp only [q11EdgeS005G017082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50639249867 : Int) * (50639249867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2564333627092459517689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P07AtanDown ^ 2) = (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) := pow_two q11EdgeS005G017082P07AtanDown
  have hBridge8 : (q11EdgeS005G017082P07AtanDown ^ 2) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P07AtanDown ^ 2)) = N3.frac (-2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P07AtanH3 = N3.frac (144450369508441150045479370337105964202088852360719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_270e6a2c71b33dac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P07AtanH4 = N3.frac (13275105013117088786108735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9b457bdb1d2022d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2564333627092459517689 : Int) * (13275105013117088786108735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-34041798188319836669346871686579249121209913415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH4) = N3.frac (-34041798188319836669346871686579249121209913415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-34041798188319836669346871686579249121209913415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144450369508441150045479370337105964202088852360719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH4)) = N3.frac (144450369508441150045479370337105964202088852360719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144450369508441150045479370337105964202088852360719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144450369508441150045479370337105964202088852360719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH4)) = q11EdgeS005G017082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P07AtanDown ^ 2) 3 2 q11EdgeS005G017082P07AtanH4 q11EdgeS005G017082P07AtanH3 q11EdgeS005G017082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3be95a9910370541 : q11EdgeS005G017082P07AtanH2 = N3.frac (1222572921191538205836690549867654168204137126042100735475206054456839212813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P07AtanH2_exact : hsum (-q11EdgeS005G017082P07AtanDown ^ 2) 2 4 = q11EdgeS005G017082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G017082P07AtanDown = N3.frac (50639249867) (1099511627776) := by simp only [q11EdgeS005G017082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50639249867 : Int) * (50639249867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2564333627092459517689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P07AtanDown ^ 2) = (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) := pow_two q11EdgeS005G017082P07AtanDown
  have hBridge8 : (q11EdgeS005G017082P07AtanDown ^ 2) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P07AtanDown ^ 2)) = N3.frac (-2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P07AtanH2 = N3.frac (1222572921191538205836690549867654168204137126042100735475206054456839212813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3be95a9910370541
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P07AtanH3 = N3.frac (144450369508441150045479370337105964202088852360719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_270e6a2c71b33dac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2564333627092459517689 : Int) * (144450369508441150045479370337105964202088852360719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-370418939976426912906923629437672652861842898540640500613408607789258391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH3) = N3.frac (-370418939976426912906923629437672652861842898540640500613408607789258391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-370418939976426912906923629437672652861842898540640500613408607789258391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222572921191538205836690549867654168204137126042100735475206054456839212813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH3)) = N3.frac (1222572921191538205836690549867654168204137126042100735475206054456839212813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222572921191538205836690549867654168204137126042100735475206054456839212813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222572921191538205836690549867654168204137126042100735475206054456839212813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH3)) = q11EdgeS005G017082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P07AtanDown ^ 2) 2 3 q11EdgeS005G017082P07AtanH3 q11EdgeS005G017082P07AtanH2 q11EdgeS005G017082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e16b8f06ffcea85a : q11EdgeS005G017082P07AtanH1 = N3.frac (2463929941635267024334534795948714269570050432781931047957164283088955727539078278091286098002796123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P07AtanH1_exact : hsum (-q11EdgeS005G017082P07AtanDown ^ 2) 1 5 = q11EdgeS005G017082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G017082P07AtanDown = N3.frac (50639249867) (1099511627776) := by simp only [q11EdgeS005G017082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50639249867 : Int) * (50639249867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2564333627092459517689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P07AtanDown ^ 2) = (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) := pow_two q11EdgeS005G017082P07AtanDown
  have hBridge8 : (q11EdgeS005G017082P07AtanDown ^ 2) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P07AtanDown ^ 2)) = N3.frac (-2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P07AtanH1 = N3.frac (2463929941635267024334534795948714269570050432781931047957164283088955727539078278091286098002796123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e16b8f06ffcea85a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P07AtanH2 = N3.frac (1222572921191538205836690549867654168204137126042100735475206054456839212813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3be95a9910370541
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2564333627092459517689 : Int) * (1222572921191538205836690549867654168204137126042100735475206054456839212813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3135084853384120831715274677118422796073290540002901331668773945708055737561557185235112408949157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH2) = N3.frac (-3135084853384120831715274677118422796073290540002901331668773945708055737561557185235112408949157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3135084853384120831715274677118422796073290540002901331668773945708055737561557185235112408949157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463929941635267024334534795948714269570050432781931047957164283088955727539078278091286098002796123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH2)) = N3.frac (2463929941635267024334534795948714269570050432781931047957164283088955727539078278091286098002796123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463929941635267024334534795948714269570050432781931047957164283088955727539078278091286098002796123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463929941635267024334534795948714269570050432781931047957164283088955727539078278091286098002796123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH2)) = q11EdgeS005G017082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P07AtanDown ^ 2) 1 4 q11EdgeS005G017082P07AtanH2 q11EdgeS005G017082P07AtanH1 q11EdgeS005G017082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_666422be8edf1839 : q11EdgeS005G017082P07AtanH0 = N3.frac (8941177489167002986784111573406760575870137742843846744221548341327447479945565488700975469526399461359035313448864085428093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P07AtanH0_exact : hsum (-q11EdgeS005G017082P07AtanDown ^ 2) 0 6 = q11EdgeS005G017082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G017082P07AtanDown = N3.frac (50639249867) (1099511627776) := by simp only [q11EdgeS005G017082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (50639249867 : Int) * (50639249867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2564333627092459517689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P07AtanDown ^ 2) = (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) := pow_two q11EdgeS005G017082P07AtanDown
  have hBridge8 : (q11EdgeS005G017082P07AtanDown ^ 2) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P07AtanDown ^ 2)) = N3.frac (-2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P07AtanH0 = N3.frac (8941177489167002986784111573406760575870137742843846744221548341327447479945565488700975469526399461359035313448864085428093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_666422be8edf1839
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P07AtanH1 = N3.frac (2463929941635267024334534795948714269570050432781931047957164283088955727539078278091286098002796123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e16b8f06ffcea85a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2564333627092459517689 : Int) * (2463929941635267024334534795948714269570050432781931047957164283088955727539078278091286098002796123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6318338404135276373648357583675568682292829309412727736686329085896530342789250690745679589278124566369177436705979119747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH1) = N3.frac (-6318338404135276373648357583675568682292829309412727736686329085896530342789250690745679589278124566369177436705979119747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6318338404135276373648357583675568682292829309412727736686329085896530342789250690745679589278124566369177436705979119747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941177489167002986784111573406760575870137742843846744221548341327447479945565488700975469526399461359035313448864085428093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH1)) = N3.frac (8941177489167002986784111573406760575870137742843846744221548341327447479945565488700975469526399461359035313448864085428093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941177489167002986784111573406760575870137742843846744221548341327447479945565488700975469526399461359035313448864085428093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941177489167002986784111573406760575870137742843846744221548341327447479945565488700975469526399461359035313448864085428093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P07AtanDown ^ 2)) * q11EdgeS005G017082P07AtanH1)) = q11EdgeS005G017082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P07AtanDown ^ 2) 0 5 q11EdgeS005G017082P07AtanH1 q11EdgeS005G017082P07AtanH0 q11EdgeS005G017082P07AtanH1_exact hBridge33
theorem q11EdgeS005G017082P07AtanP0_exact : (q11EdgeS005G017082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G017082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0370d52fb3ee2b68 : q11EdgeS005G017082P07AtanP1 = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P07AtanP1_exact : (q11EdgeS005G017082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G017082P07AtanP1 = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0370d52fb3ee2b68
  have hBridge2 : q11EdgeS005G017082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P07AtanDown = N3.frac (50639249867) (1099511627776) := by simp only [q11EdgeS005G017082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50639249867 : Int) * (50639249867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2564333627092459517689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P07AtanDown ^ 2) = (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) := pow_two q11EdgeS005G017082P07AtanDown
  have hBridge10 : (q11EdgeS005G017082P07AtanDown ^ 2) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2564333627092459517689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2564333627092459517689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P07AtanP0 * (q11EdgeS005G017082P07AtanDown ^ 2)) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2564333627092459517689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2564333627092459517689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P07AtanP0 * (q11EdgeS005G017082P07AtanDown ^ 2)) = q11EdgeS005G017082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P07AtanDown ^ 2) 0 q11EdgeS005G017082P07AtanP0 q11EdgeS005G017082P07AtanP1 q11EdgeS005G017082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_592f5f5ab5440f50 : q11EdgeS005G017082P07AtanP2 = N3.frac (6575806951037169229700756818417282503900721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P07AtanP2_exact : (q11EdgeS005G017082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G017082P07AtanP2 = N3.frac (6575806951037169229700756818417282503900721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_592f5f5ab5440f50
  have hBridge2 : q11EdgeS005G017082P07AtanP1 = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0370d52fb3ee2b68
  have hBridge3 : q11EdgeS005G017082P07AtanDown = N3.frac (50639249867) (1099511627776) := by simp only [q11EdgeS005G017082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50639249867 : Int) * (50639249867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2564333627092459517689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P07AtanDown ^ 2) = (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) := pow_two q11EdgeS005G017082P07AtanDown
  have hBridge10 : (q11EdgeS005G017082P07AtanDown ^ 2) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2564333627092459517689 : Int) * (2564333627092459517689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6575806951037169229700756818417282503900721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P07AtanP1 * (q11EdgeS005G017082P07AtanDown ^ 2)) = N3.frac (6575806951037169229700756818417282503900721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6575806951037169229700756818417282503900721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6575806951037169229700756818417282503900721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P07AtanP1 * (q11EdgeS005G017082P07AtanDown ^ 2)) = q11EdgeS005G017082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P07AtanDown ^ 2) 1 q11EdgeS005G017082P07AtanP1 q11EdgeS005G017082P07AtanP2 q11EdgeS005G017082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3907cde2df1193e4 : q11EdgeS005G017082P07AtanP3 = N3.frac (16862562889812951521720208162106974071940517622497785924799353769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P07AtanP3_exact : (q11EdgeS005G017082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G017082P07AtanP3 = N3.frac (16862562889812951521720208162106974071940517622497785924799353769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3907cde2df1193e4
  have hBridge2 : q11EdgeS005G017082P07AtanP2 = N3.frac (6575806951037169229700756818417282503900721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_592f5f5ab5440f50
  have hBridge3 : q11EdgeS005G017082P07AtanDown = N3.frac (50639249867) (1099511627776) := by simp only [q11EdgeS005G017082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50639249867 : Int) * (50639249867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2564333627092459517689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P07AtanDown ^ 2) = (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) := pow_two q11EdgeS005G017082P07AtanDown
  have hBridge10 : (q11EdgeS005G017082P07AtanDown ^ 2) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6575806951037169229700756818417282503900721 : Int) * (2564333627092459517689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (16862562889812951521720208162106974071940517622497785924799353769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P07AtanP2 * (q11EdgeS005G017082P07AtanDown ^ 2)) = N3.frac (16862562889812951521720208162106974071940517622497785924799353769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16862562889812951521720208162106974071940517622497785924799353769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (16862562889812951521720208162106974071940517622497785924799353769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P07AtanP2 * (q11EdgeS005G017082P07AtanDown ^ 2)) = q11EdgeS005G017082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P07AtanDown ^ 2) 2 q11EdgeS005G017082P07AtanP2 q11EdgeS005G017082P07AtanP3 q11EdgeS005G017082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1281777f6352eace : q11EdgeS005G017082P07AtanP4 = N3.frac (43241237057308751759060486224654569838167278431872012827683426359793211236580624319841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P07AtanP4_exact : (q11EdgeS005G017082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G017082P07AtanP4 = N3.frac (43241237057308751759060486224654569838167278431872012827683426359793211236580624319841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1281777f6352eace
  have hBridge2 : q11EdgeS005G017082P07AtanP3 = N3.frac (16862562889812951521720208162106974071940517622497785924799353769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3907cde2df1193e4
  have hBridge3 : q11EdgeS005G017082P07AtanDown = N3.frac (50639249867) (1099511627776) := by simp only [q11EdgeS005G017082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50639249867 : Int) * (50639249867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2564333627092459517689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P07AtanDown ^ 2) = (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) := pow_two q11EdgeS005G017082P07AtanDown
  have hBridge10 : (q11EdgeS005G017082P07AtanDown ^ 2) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16862562889812951521720208162106974071940517622497785924799353769 : Int) * (2564333627092459517689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (43241237057308751759060486224654569838167278431872012827683426359793211236580624319841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P07AtanP3 * (q11EdgeS005G017082P07AtanDown ^ 2)) = N3.frac (43241237057308751759060486224654569838167278431872012827683426359793211236580624319841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43241237057308751759060486224654569838167278431872012827683426359793211236580624319841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (43241237057308751759060486224654569838167278431872012827683426359793211236580624319841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P07AtanP3 * (q11EdgeS005G017082P07AtanDown ^ 2)) = q11EdgeS005G017082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P07AtanDown ^ 2) 3 q11EdgeS005G017082P07AtanP3 q11EdgeS005G017082P07AtanP4 q11EdgeS005G017082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_36738361f78588a7 : q11EdgeS005G017082P07AtanP5 = N3.frac (110884958263133422179748687592853352787341690161787944401716625276421163008683376732733019391482002533167449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P07AtanP5_exact : (q11EdgeS005G017082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G017082P07AtanP5 = N3.frac (110884958263133422179748687592853352787341690161787944401716625276421163008683376732733019391482002533167449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_36738361f78588a7
  have hBridge2 : q11EdgeS005G017082P07AtanP4 = N3.frac (43241237057308751759060486224654569838167278431872012827683426359793211236580624319841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1281777f6352eace
  have hBridge3 : q11EdgeS005G017082P07AtanDown = N3.frac (50639249867) (1099511627776) := by simp only [q11EdgeS005G017082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50639249867 : Int) * (50639249867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2564333627092459517689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P07AtanDown ^ 2) = (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) := pow_two q11EdgeS005G017082P07AtanDown
  have hBridge10 : (q11EdgeS005G017082P07AtanDown ^ 2) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43241237057308751759060486224654569838167278431872012827683426359793211236580624319841 : Int) * (2564333627092459517689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (110884958263133422179748687592853352787341690161787944401716625276421163008683376732733019391482002533167449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P07AtanP4 * (q11EdgeS005G017082P07AtanDown ^ 2)) = N3.frac (110884958263133422179748687592853352787341690161787944401716625276421163008683376732733019391482002533167449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110884958263133422179748687592853352787341690161787944401716625276421163008683376732733019391482002533167449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (110884958263133422179748687592853352787341690161787944401716625276421163008683376732733019391482002533167449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P07AtanP4 * (q11EdgeS005G017082P07AtanDown ^ 2)) = q11EdgeS005G017082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P07AtanDown ^ 2) 4 q11EdgeS005G017082P07AtanP4 q11EdgeS005G017082P07AtanP5 q11EdgeS005G017082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_10f64009d6786b2f : q11EdgeS005G017082P07AtanP6 = N3.frac (284346027212896918643091409368067116150340435422912072729329328438562425354325922987471986370440756092841582521648061560014505361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P07AtanP6_exact : (q11EdgeS005G017082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G017082P07AtanP6 = N3.frac (284346027212896918643091409368067116150340435422912072729329328438562425354325922987471986370440756092841582521648061560014505361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_10f64009d6786b2f
  have hBridge2 : q11EdgeS005G017082P07AtanP5 = N3.frac (110884958263133422179748687592853352787341690161787944401716625276421163008683376732733019391482002533167449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_36738361f78588a7
  have hBridge3 : q11EdgeS005G017082P07AtanDown = N3.frac (50639249867) (1099511627776) := by simp only [q11EdgeS005G017082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (50639249867 : Int) * (50639249867 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2564333627092459517689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P07AtanDown ^ 2) = (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanDown) := pow_two q11EdgeS005G017082P07AtanDown
  have hBridge10 : (q11EdgeS005G017082P07AtanDown ^ 2) = N3.frac (2564333627092459517689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110884958263133422179748687592853352787341690161787944401716625276421163008683376732733019391482002533167449 : Int) * (2564333627092459517689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (284346027212896918643091409368067116150340435422912072729329328438562425354325922987471986370440756092841582521648061560014505361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P07AtanP5 * (q11EdgeS005G017082P07AtanDown ^ 2)) = N3.frac (284346027212896918643091409368067116150340435422912072729329328438562425354325922987471986370440756092841582521648061560014505361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (284346027212896918643091409368067116150340435422912072729329328438562425354325922987471986370440756092841582521648061560014505361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (284346027212896918643091409368067116150340435422912072729329328438562425354325922987471986370440756092841582521648061560014505361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P07AtanP5 * (q11EdgeS005G017082P07AtanDown ^ 2)) = q11EdgeS005G017082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P07AtanDown ^ 2) 5 q11EdgeS005G017082P07AtanP5 q11EdgeS005G017082P07AtanP6 q11EdgeS005G017082P07AtanP5_exact hBridge19
def q11EdgeS005G017082P07AtanSeries : QI := ⟨((7115820515379004595816360975481202074043936661658202493544327859237240907245556282970380202877287717748788564942111634424833235368594332786461099420632910745773 : Rat) / (45045 * 2 ^ 520)), ((7115820515519623859050896624151879991067373791014043487233650578934037947731775891318000842696664621140975248118691382528443299911672139849177047354478708043603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G017082P07AtanShifted : QI := ⟨((7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G017082P07AtanPositive : QI := ⟨((7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G017082P07AtanValue : QI := ⟨((-280194713943 : Rat) / 549755813888), ((-140097356971 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6fe0adc4d979820d : q11EdgeS005G017082P07AtanSeries.lo = N3.frac (7115820515379004595816360975481202074043936661658202493544327859237240907245556282970380202877287717748788564942111634424833235368594332786461099420632910745773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e692386f7bf5d4a8 : q11EdgeS005G017082P07AtanSeries.hi = N3.frac (7115820515519623859050896624151879991067373791014043487233650578934037947731775891318000842696664621140975248118691382528443299911672139849177047354478708043603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P07AtanSeries_exact : atser q11EdgeS005G017082P07AtanRatio = q11EdgeS005G017082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G017082P07AtanRatio q11EdgeS005G017082P07AtanDown q11EdgeS005G017082P07AtanUp q11EdgeS005G017082P07AtanH0 q11EdgeS005G017082P07AtanP6 q11EdgeS005G017082P07AtanSeries
    q11EdgeS005G017082P07AtanDown_exact q11EdgeS005G017082P07AtanUp_exact q11EdgeS005G017082P07AtanH0_exact q11EdgeS005G017082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P07AtanDown = N3.frac (50639249867) (1099511627776) := by simp only [q11EdgeS005G017082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P07AtanUp = N3.frac (12659812467) (274877906944) := by simp only [q11EdgeS005G017082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P07AtanH0 = N3.frac (8941177489167002986784111573406760575870137742843846744221548341327447479945565488700975469526399461359035313448864085428093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_666422be8edf1839
  have hBridge7 : q11EdgeS005G017082P07AtanP6 = N3.frac (284346027212896918643091409368067116150340435422912072729329328438562425354325922987471986370440756092841582521648061560014505361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_10f64009d6786b2f
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (50639249867 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G017082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (50639249867 : Int) * (8941177489167002986784111573406760575870137742843846744221548341327447479945565488700975469526399461359035313448864085428093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (452774520979123549939295924751351461228532716103576946444089424862100015402282962340940662047984986476614400635813693949315635088313631 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanH0) = N3.frac (452774520979123549939295924751351461228532716103576946444089424862100015402282962340940662047984986476614400635813693949315635088313631) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (50639249867 : Int) * (284346027212896918643091409368067116150340435422912072729329328438562425354325922987471986370440756092841582521648061560014505361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (14399069520722668668081876472310735265563200446494422267711384522131671615795246423517993028475567870705807547361436125973772353120090036987 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanP6) = N3.frac (14399069520722668668081876472310735265563200446494422267711384522131671615795246423517993028475567870705807547361436125973772353120090036987) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (14399069520722668668081876472310735265563200446494422267711384522131671615795246423517993028475567870705807547361436125973772353120090036987 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (14399069520722668668081876472310735265563200446494422267711384522131671615795246423517993028475567870705807547361436125973772353120090036987 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanP6) / (13 : Rat)) = N3.frac (14399069520722668668081876472310735265563200446494422267711384522131671615795246423517993028475567870705807547361436125973772353120090036987) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((452774520979123549939295924751351461228532716103576946444089424862100015402282962340940662047984986476614400635813693949315635088313631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (14399069520722668668081876472310735265563200446494422267711384522131671615795246423517993028475567870705807547361436125973772353120090036987 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7115820515379004595816360975481202074043936661658202493544327859237240907245556282970380202877287717748788564942111634424833235368594332786461099420632910745773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanH0) - ((q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanP6) / (13 : Rat))) = N3.frac (7115820515379004595816360975481202074043936661658202493544327859237240907245556282970380202877287717748788564942111634424833235368594332786461099420632910745773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((452774520979123549939295924751351461228532716103576946444089424862100015402282962340940662047984986476614400635813693949315635088313631 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (14399069520722668668081876472310735265563200446494422267711384522131671615795246423517993028475567870705807547361436125973772353120090036987 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7115820515379004695601912754089295943851340614771597883897306953443587222485451021342864500338345432728480252277796978416079538583346685784703506542856867065683 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanH0) + ((q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanP6) / (13 : Rat))) = N3.frac (7115820515379004695601912754089295943851340614771597883897306953443587222485451021342864500338345432728480252277796978416079538583346685784703506542856867065683) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((12659812467 : Int) * 1099511627776 - (50639249867 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G017082P07AtanUp - q11EdgeS005G017082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7115820515379004695601912754089295943851340614771597883897306953443587222485451021342864500338345432728480252277796978416079538583346685784703506542856867065683 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7115820515519623859050896624151879991067373791014043487233650578934037947731775891318000842696664621140975248118691382528443299911672139849177047354478708043603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanH0) + ((q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P07AtanUp - q11EdgeS005G017082P07AtanDown)) = N3.frac (7115820515519623859050896624151879991067373791014043487233650578934037947731775891318000842696664621140975248118691382528443299911672139849177047354478708043603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G017082P07AtanSeries.lo = N3.frac (7115820515379004595816360975481202074043936661658202493544327859237240907245556282970380202877287717748788564942111634424833235368594332786461099420632910745773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fe0adc4d979820d
  have hBridge52 : q11EdgeS005G017082P07AtanSeries.hi = N3.frac (7115820515519623859050896624151879991067373791014043487233650578934037947731775891318000842696664621140975248118691382528443299911672139849177047354478708043603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e692386f7bf5d4a8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7115820515379004595816360975481202074043936661658202493544327859237240907245556282970380202877287717748788564942111634424833235368594332786461099420632910745773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7115820515379004595816360975481202074043936661658202493544327859237240907245556282970380202877287717748788564942111634424833235368594332786461099420632910745773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanH0) - ((q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanP6) / (13 : Rat))) = q11EdgeS005G017082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7115820515519623859050896624151879991067373791014043487233650578934037947731775891318000842696664621140975248118691382528443299911672139849177047354478708043603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7115820515519623859050896624151879991067373791014043487233650578934037947731775891318000842696664621140975248118691382528443299911672139849177047354478708043603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanH0) + ((q11EdgeS005G017082P07AtanDown * q11EdgeS005G017082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P07AtanUp - q11EdgeS005G017082P07AtanDown)) = q11EdgeS005G017082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b6cf350cf8c8bf89 : q11EdgeS005G017082P07AtanShifted.lo = N3.frac (7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39de7b27709df027 : q11EdgeS005G017082P07AtanShifted.hi = N3.frac (1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P07AtanShifted_exact : atanS q11EdgeS005G017082P07AtanReduced = q11EdgeS005G017082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G017082P07AtanReduced q11EdgeS005G017082P07AtanRatio q11EdgeS005G017082P07AtanIndex q11EdgeS005G017082P07AtanSeries q11EdgeS005G017082P07AtanShifted
    q11EdgeS005G017082P07AtanIndex_exact q11EdgeS005G017082P07AtanRatio_exact q11EdgeS005G017082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082P07AtanSeries.lo = N3.frac (7115820515379004595816360975481202074043936661658202493544327859237240907245556282970380202877287717748788564942111634424833235368594332786461099420632910745773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fe0adc4d979820d
  have hBridge9 : q11EdgeS005G017082P07AtanSeries.hi = N3.frac (7115820515519623859050896624151879991067373791014043487233650578934037947731775891318000842696664621140975248118691382528443299911672139849177047354478708043603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e692386f7bf5d4a8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7115820515379004595816360975481202074043936661658202493544327859237240907245556282970380202877287717748788564942111634424833235368594332786461099420632910745773 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G017082P07AtanSeries.lo) = N3.frac (7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7115820515519623859050896624151879991067373791014043487233650578934037947731775891318000842696664621140975248118691382528443299911672139849177047354478708043603 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G017082P07AtanSeries.hi) = N3.frac (1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G017082P07AtanShifted.lo = N3.frac (7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6cf350cf8c8bf89
  have hBridge21 : q11EdgeS005G017082P07AtanShifted.hi = N3.frac (1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39de7b27709df027
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G017082P07AtanSeries.lo) = q11EdgeS005G017082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G017082P07AtanSeries.hi) = q11EdgeS005G017082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G017082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0f6930351f9eae1b : q11EdgeS005G017082P07AtanPositive.lo = N3.frac (7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e1a9037f8cd066c : q11EdgeS005G017082P07AtanPositive.hi = N3.frac (1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P07AtanPositive_exact : atanP q11EdgeS005G017082P07AtanMagnitude = q11EdgeS005G017082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082P07AtanMagnitude q11EdgeS005G017082P07AtanReduced q11EdgeS005G017082P07AtanShifted q11EdgeS005G017082P07AtanPositive
    q11EdgeS005G017082P07AtanReduced_exact q11EdgeS005G017082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P07AtanMagnitude = N3.frac (324565049349536592493) (580692949459375000000) := by simp only [q11EdgeS005G017082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (580692949459375000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (324565049349536592493 : Int) * 1 ≤ (1 : Int) * 580692949459375000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P07AtanShifted.lo = N3.frac (7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6cf350cf8c8bf89
  have hBridge10 : q11EdgeS005G017082P07AtanShifted.hi = N3.frac (1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39de7b27709df027
  have hBridge11 : q11EdgeS005G017082P07AtanPositive.lo = N3.frac (7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f6930351f9eae1b
  have hBridge12 : q11EdgeS005G017082P07AtanPositive.hi = N3.frac (1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e1a9037f8cd066c
  have hInt13 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G017082P07AtanShifted.lo = q11EdgeS005G017082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G017082P07AtanShifted.hi = q11EdgeS005G017082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G017082P07AtanValue_exact : atanI q11EdgeS005G017082P07AtanArgument = q11EdgeS005G017082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G017082P07AtanArgument q11EdgeS005G017082P07AtanMagnitude q11EdgeS005G017082P07AtanPositive q11EdgeS005G017082P07AtanValue
    q11EdgeS005G017082P07AtanMagnitude_exact q11EdgeS005G017082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P07AtanArgument = N3.frac (-324565049349536592493) (580692949459375000000) := by simp only [q11EdgeS005G017082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (580692949459375000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-324565049349536592493 : Int) * 1 < (0 : Int) * 580692949459375000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P07AtanPositive.lo = N3.frac (7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f6930351f9eae1b
  have hBridge10 : q11EdgeS005G017082P07AtanPositive.hi = N3.frac (1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e1a9037f8cd066c
  have hBridge11 : (-q11EdgeS005G017082P07AtanPositive.hi) = N3.frac (-1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt13 : (-560389427886 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (-1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2528749110882184848305953259263496428799195371348798364238760700857725329023217541839468640639816593313196713479357493016099332551429861229016033678892792313968423736593874944 rfl
  have hInt14 : (-1503019190881031290787305130544257375993833158998980170843709427971065175897264204434687440193967425440118199380946101052715961255938935827915076776880851744791375340433689031 : Int) * 1099511627776 < ((-560389427886 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 420248487771449362388929338608487647432777447931398704606736492660081608157753764654869385536590461864037100251161374956104493870758289372727636826376046086031576263406125055 rfl
  have hBridge15 : (rdn (-q11EdgeS005G017082P07AtanPositive.hi)) = N3.frac (-560389427886) 1099511627776 := root129_rdn_cert (-560389427886 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G017082P07AtanPositive.lo) = N3.frac (-7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-560389427884 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12643756033896684172121692544130379464276349566843373025357969668229295944946715084357722346935297056980324186318750822610668890171645642761970148964369862875607823151332851711 rfl
  have hInt19 : (-7515095954391745955947906033926753191011081975595720282431163719269285894156759177194424994304087518986582948591267546134428822400949367909120268765560282187387405480989757213 : Int) * 1099511627776 ≤ (-560389427884 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2101231959371486881352720445229540916883514529557612318869516299359738740958141448113967783946738218905844882333843517250350241939295110246748203561974329124392176848667148288 rfl
  have hBridge20 : (rup (-q11EdgeS005G017082P07AtanPositive.lo)) = N3.frac (-560389427884) 1099511627776 := root129_rup_cert (-560389427884 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G017082P07AtanValue.lo = N3.frac (-280194713943) (549755813888) := by simp only [q11EdgeS005G017082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G017082P07AtanValue.hi = N3.frac (-140097356971) (274877906944) := by simp only [q11EdgeS005G017082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-560389427886 : Int) * 549755813888 = (-280194713943 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G017082P07AtanPositive.hi)) = q11EdgeS005G017082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-560389427884 : Int) * 274877906944 = (-140097356971 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G017082P07AtanPositive.lo)) = q11EdgeS005G017082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G017082P07 : EV := ⟨⟨((-44178762855 : Rat) / 1099511627776), ((-44178762437 : Rat) / 1099511627776)⟩, ⟨((348359748585 : Rat) / 2199023255552), ((348359750037 : Rat) / 2199023255552)⟩, ⟨((-280194713943 : Rat) / 549755813888), ((-140097356971 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G017082P07AtU_exact : edge q11EdgeS005G017082P07U q11EdgeS005G017082Y = q11EdgeS005G017082P07 := by
  refine q11Edge082_exact q11EdgeS005G017082P07U q11EdgeS005G017082Y q11EdgeS005G017082P07LogArgument q11EdgeS005G017082P07AtanArgument q11EdgeS005G017082P07LogValue q11EdgeS005G017082P07AtanValue q11EdgeS005G017082P07
    q11EdgeS005G017082P07LogArgument_exact q11EdgeS005G017082P07AtanArgument_exact q11EdgeS005G017082P07LogValue_exact q11EdgeS005G017082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P07U = N3.frac (-324565049349536592493) (567780582927804730625) := by simp only [q11EdgeS005G017082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (567780582927804730625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-324565049349536592493 : Int) * 1 < (0 : Int) * 567780582927804730625 := by decide +kernel
  have hBridge19 : q11EdgeS005G017082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 908448932684487569 ≤ (929108719135000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G017082P07LogValue.lo = N3.frac (348359748585) (1099511627776) := by simp only [q11EdgeS005G017082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G017082P07LogValue.hi = N3.frac (348359750037) (1099511627776) := by simp only [q11EdgeS005G017082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (348359748585 : Int) * (2199023255552 : Int) = (348359748585 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P07LogValue.lo) = N3.frac (348359748585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (348359750037 : Int) * (2199023255552 : Int) = (348359750037 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P07LogValue.hi) = N3.frac (348359750037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G017082P07AtanValue.lo = N3.frac (-280194713943) (549755813888) := by simp only [q11EdgeS005G017082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G017082P07AtanValue.hi = N3.frac (-140097356971) (274877906944) := by simp only [q11EdgeS005G017082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((348359750037 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1850663505515 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1850663505515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (567780582927804730625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (249712541181822694103906779136000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-324565049349536592493 : Int) * (-1850663505515 : Int) * (249712541181822694103906779136000 : Int) = (120132138399372472160772682619779 : Int) * 567780582927804730625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P07LogValue.hi) - (1 : Rat))) = N3.frac (120132138399372472160772682619779) (249712541181822694103906779136000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (929108719135000000 : Int) * (-280194713943 : Int) * (7803516911931959190747086848 : Int) = (-4067677371562163365614140625 : Int) * 908448932684487569 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G017082Y * q11EdgeS005G017082P07AtanValue.lo) = N3.frac (-4067677371562163365614140625) (7803516911931959190747086848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (249712541181822694103906779136000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (249712541181822694103906779136000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((120132138399372472160772682619779 : Int) * 7803516911931959190747086848 + (-4067677371562163365614140625 : Int) * 249712541181822694103906779136000) * (249712541181822694103906779136000 : Int) = (-10033537490616755538879817380221 : Int) * 249712541181822694103906779136000 * 7803516911931959190747086848 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P07AtanValue.lo)) = N3.frac (-10033537490616755538879817380221) (249712541181822694103906779136000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((348359748585 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1850663506967 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1850663506967) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (567780582927804730625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1248562705909113470519533895680000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-324565049349536592493 : Int) * (-1850663506967 : Int) * (1248562705909113470519533895680000 : Int) = (600660692468130812459390545398731 : Int) * 567780582927804730625 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P07LogValue.lo) - (1 : Rat))) = N3.frac (600660692468130812459390545398731) (1248562705909113470519533895680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3901758455965979595373543424 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (929108719135000000 : Int) * (-140097356971 : Int) * (3901758455965979595373543424 : Int) = (-2033838685773823020938828125 : Int) * 908448932684487569 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G017082Y * q11EdgeS005G017082P07AtanValue.hi) = N3.frac (-2033838685773823020938828125) (3901758455965979595373543424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1248562705909113470519533895680000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3901758455965979595373543424 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1248562705909113470519533895680000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((600660692468130812459390545398731 : Int) * 3901758455965979595373543424 + (-2033838685773823020938828125 : Int) * 1248562705909113470519533895680000) * (1248562705909113470519533895680000 : Int) = (-50167686979492554241034454601269 : Int) * 1248562705909113470519533895680000 * 3901758455965979595373543424 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P07AtanValue.hi)) = N3.frac (-50167686979492554241034454601269) (1248562705909113470519533895680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (249712541181822694103906779136000 : Nat) := by decide +kernel
  have hInt79 : (-44178762855 : Int) * 249712541181822694103906779136000 ≤ (-10033537490616755538879817380221 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-10033537490616755538879817380221 : Int) * 1099511627776 < ((-44178762855 : Int)+1) * 249712541181822694103906779136000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P07AtanValue.lo))) = N3.frac (-44178762855) 1099511627776 := root129_rdn_cert (-44178762855 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1248562705909113470519533895680000 : Nat) := by decide +kernel
  have hInt83 : ((-44178762437 : Int)-1) * 1248562705909113470519533895680000 < (-50167686979492554241034454601269 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-50167686979492554241034454601269 : Int) * 1099511627776 ≤ (-44178762437 : Int) * 1248562705909113470519533895680000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P07AtanValue.hi))) = N3.frac (-44178762437) 1099511627776 := root129_rup_cert (-44178762437 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G017082P07.g.lo = N3.frac (-44178762855) (1099511627776) := by simp only [q11EdgeS005G017082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-44178762855 : Int) * 1099511627776 = (-44178762855 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P07AtanValue.lo))) = q11EdgeS005G017082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G017082P07.g.hi = N3.frac (-44178762437) (1099511627776) := by simp only [q11EdgeS005G017082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-44178762437 : Int) * 1099511627776 = (-44178762437 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G017082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P07AtanValue.hi))) = q11EdgeS005G017082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G017082P07.l.lo = N3.frac (348359748585) (2199023255552) := by simp only [q11EdgeS005G017082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (348359748585 : Int) * 2199023255552 = (348359748585 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P07LogValue.lo) = q11EdgeS005G017082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G017082P07.l.hi = N3.frac (348359750037) (2199023255552) := by simp only [q11EdgeS005G017082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (348359750037 : Int) * 2199023255552 = (348359750037 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P07LogValue.hi) = q11EdgeS005G017082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G017082P07.a.lo = N3.frac (-280194713943) (549755813888) := by simp only [q11EdgeS005G017082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-280194713943 : Int) * 549755813888 = (-280194713943 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G017082P07AtanValue.lo = q11EdgeS005G017082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G017082P07.a.hi = N3.frac (-140097356971) (274877906944) := by simp only [q11EdgeS005G017082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-140097356971 : Int) * 274877906944 = (-140097356971 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G017082P07AtanValue.hi = q11EdgeS005G017082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G017082P07_exact : edge (q11EdgeS005G017082X - pinnedEdge 7) q11EdgeS005G017082Y = q11EdgeS005G017082P07 := by
  rw [q11EdgeS005G017082P07U_exact]
  exact q11EdgeS005G017082P07AtU_exact

end Li2Lean.P0.Q11Data
end
