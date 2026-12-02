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

def q11EdgeS005G017082P01U : Rat := ((405081551385267821903 : Rat) / 2271122331711218922500)
def q11EdgeS005G017082P01LogArgument : Rat := ((5559359888101947344518555567699881726541409 : Rat) / 5157996645597403915744849050722061006250000)
def q11EdgeS005G017082P01AtanArgument : Rat := ((405081551385267821903 : Rat) / 2322771797837500000000)
theorem q11EdgeS005G017082P01U_exact : q11EdgeS005G017082X - pinnedEdge 1 = q11EdgeS005G017082P01U := by
  have hBridge1 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2271122331711218922500 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2513504851553949835681 : Int) * 32 - (12 : Int) * 4542244663422437845000) * (2271122331711218922500 : Int) = (405081551385267821903 : Int) * 4542244663422437845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082X - pinnedEdge 1) = N3.frac (405081551385267821903) (2271122331711218922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G017082P01U = N3.frac (405081551385267821903) (2271122331711218922500) := by simp only [q11EdgeS005G017082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2271122331711218922500 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2271122331711218922500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (405081551385267821903 : Int) * 2271122331711218922500 = (405081551385267821903 : Int) * 2271122331711218922500 := by decide +kernel
  have hBridge12 : (q11EdgeS005G017082X - pinnedEdge 1) = q11EdgeS005G017082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G017082P01LogArgument_exact : q11EdgeS005G017082P01U ^ 2 + q11EdgeS005G017082Y ^ 2 = q11EdgeS005G017082P01LogArgument := by
  have hBridge1 : q11EdgeS005G017082P01U = N3.frac (405081551385267821903) (2271122331711218922500) := by simp only [q11EdgeS005G017082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2271122331711218922500 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2271122331711218922500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (405081551385267821903 : Int) * (405081551385267821903 : Int) * (5157996645597403915744849050722061006250000 : Int) = (164091063272695374842149317699881726541409 : Int) * 2271122331711218922500 * 2271122331711218922500 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P01U * q11EdgeS005G017082P01U) = N3.frac (164091063272695374842149317699881726541409) (5157996645597403915744849050722061006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P01U ^ 2) = (q11EdgeS005G017082P01U * q11EdgeS005G017082P01U) := pow_two q11EdgeS005G017082P01U
  have hBridge8 : (q11EdgeS005G017082P01U ^ 2) = N3.frac (164091063272695374842149317699881726541409) (5157996645597403915744849050722061006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (825279463295584626519175848115529761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (929108719135000000 : Int) * (929108719135000000 : Int) * (825279463295584626519175848115529761 : Int) = (863243011972680315148225000000000000 : Int) * 908448932684487569 * 908448932684487569 := by decide +kernel
  have hBridge14 : (q11EdgeS005G017082Y * q11EdgeS005G017082Y) = N3.frac (863243011972680315148225000000000000) (825279463295584626519175848115529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G017082Y ^ 2) = (q11EdgeS005G017082Y * q11EdgeS005G017082Y) := pow_two q11EdgeS005G017082Y
  have hBridge16 : (q11EdgeS005G017082Y ^ 2) = N3.frac (863243011972680315148225000000000000) (825279463295584626519175848115529761) := hBridge15.trans hBridge14
  have hInt17 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (825279463295584626519175848115529761 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((164091063272695374842149317699881726541409 : Int) * 825279463295584626519175848115529761 + (863243011972680315148225000000000000 : Int) * 5157996645597403915744849050722061006250000) * (5157996645597403915744849050722061006250000 : Int) = (5559359888101947344518555567699881726541409 : Int) * 5157996645597403915744849050722061006250000 * 825279463295584626519175848115529761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G017082P01U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = N3.frac (5559359888101947344518555567699881726541409) (5157996645597403915744849050722061006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082P01LogArgument = N3.frac (5559359888101947344518555567699881726541409) (5157996645597403915744849050722061006250000) := by simp only [q11EdgeS005G017082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5559359888101947344518555567699881726541409 : Int) * 5157996645597403915744849050722061006250000 = (5559359888101947344518555567699881726541409 : Int) * 5157996645597403915744849050722061006250000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G017082P01U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = q11EdgeS005G017082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G017082P01AtanArgument_exact : q11EdgeS005G017082P01U / q11EdgeS005G017082Y = q11EdgeS005G017082P01AtanArgument := by
  have hBridge1 : q11EdgeS005G017082P01U = N3.frac (405081551385267821903) (2271122331711218922500) := by simp only [q11EdgeS005G017082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2271122331711218922500 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (929108719135000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (405081551385267821903 : Int) * 908448932684487569 * (2322771797837500000000 : Int) = (405081551385267821903 : Int) * 2271122331711218922500 * (929108719135000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P01U / q11EdgeS005G017082Y) = N3.frac (405081551385267821903) (2322771797837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G017082P01AtanArgument = N3.frac (405081551385267821903) (2322771797837500000000) := by simp only [q11EdgeS005G017082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (405081551385267821903 : Int) * 2322771797837500000000 = (405081551385267821903 : Int) * 2322771797837500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P01U / q11EdgeS005G017082Y) = q11EdgeS005G017082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G017082P01LogK : Int := 0
def q11EdgeS005G017082P01LogDown : Rat := ((1185068789289 : Rat) / 1099511627776)
def q11EdgeS005G017082P01LogUp : Rat := ((592534394645 : Rat) / 549755813888)
def q11EdgeS005G017082P01LogY : Rat := ((85557161513 : Rat) / 2284580417065)
theorem q11EdgeS005G017082P01LogK_exact : logRed q11EdgeS005G017082P01LogArgument = q11EdgeS005G017082P01LogK := by
  have hBridge1 : q11EdgeS005G017082P01LogArgument = N3.frac (5559359888101947344518555567699881726541409) (5157996645597403915744849050722061006250000) := by simp only [q11EdgeS005G017082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (5157996645597403915744849050722061006250000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1045328102188040305042716831985493194260511 : Int) * 5559359888101947344518555567699881726541409 + (1126669038486132678360894201076556370206940 : Int) * 5157996645597403915744849050722061006250000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G017082P01LogArgument.num = (5559359888101947344518555567699881726541409 : Int) ∧ q11EdgeS005G017082P01LogArgument.den = (5157996645597403915744849050722061006250000 : Nat) := N3.canonical hInt2 (-1045328102188040305042716831985493194260511) (1126669038486132678360894201076556370206940) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5559359888101947344518555567699881726541409 := by decide +kernel
  have hInt6 : (5559359888101947344518555567699881726541409 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5559359888101947344518555567699881726541409 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 5157996645597403915744849050722061006250000 := by decide +kernel
  have hInt9 : (5157996645597403915744849050722061006250000 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 5157996645597403915744849050722061006250000 = 141 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5559359888101947344518555567699881726541409 : Int) * 1 * (5157996645597403915744849050722061006250000 : Int) = (5559359888101947344518555567699881726541409 : Int) * 5157996645597403915744849050722061006250000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P01LogArgument / pow2z (0 : Int)) = N3.frac (5559359888101947344518555567699881726541409) (5157996645597403915744849050722061006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5157996645597403915744849050722061006250000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (5559359888101947344518555567699881726541409 : Int) * 3 ≤ (4 : Int) * 5157996645597403915744849050722061006250000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G017082P01LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (5157996645597403915744849050722061006250000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 5157996645597403915744849050722061006250000 ≤ (5559359888101947344518555567699881726541409 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G017082P01LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 141 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G017082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G017082P01LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5559359888101947344518555567699881726541409 : Int) - (Nat.log2 5157996645597403915744849050722061006250000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G017082P01LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G017082P01LogDown_exact : rdn (q11EdgeS005G017082P01LogArgument / pow2z q11EdgeS005G017082P01LogK) = q11EdgeS005G017082P01LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G017082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P01LogArgument = N3.frac (5559359888101947344518555567699881726541409) (5157996645597403915744849050722061006250000) := by simp only [q11EdgeS005G017082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5559359888101947344518555567699881726541409 : Int) * 1 * (5157996645597403915744849050722061006250000 : Int) = (5559359888101947344518555567699881726541409 : Int) * 5157996645597403915744849050722061006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P01LogArgument / pow2z q11EdgeS005G017082P01LogK) = N3.frac (5559359888101947344518555567699881726541409) (5157996645597403915744849050722061006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5157996645597403915744849050722061006250000 : Nat) := by decide +kernel
  have hInt17 : (1185068789289 : Int) * 5157996645597403915744849050722061006250000 ≤ (5559359888101947344518555567699881726541409 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5559359888101947344518555567699881726541409 : Int) * 1099511627776 < ((1185068789289 : Int)+1) * 5157996645597403915744849050722061006250000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G017082P01LogArgument / pow2z q11EdgeS005G017082P01LogK)) = N3.frac (1185068789289) 1099511627776 := root129_rdn_cert (1185068789289 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P01LogDown = N3.frac (1185068789289) (1099511627776) := by simp only [q11EdgeS005G017082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1185068789289 : Int) * 1099511627776 = (1185068789289 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G017082P01LogArgument / pow2z q11EdgeS005G017082P01LogK)) = q11EdgeS005G017082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P01LogUp_exact : rup (q11EdgeS005G017082P01LogArgument / pow2z q11EdgeS005G017082P01LogK) = q11EdgeS005G017082P01LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P01LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G017082P01LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P01LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P01LogArgument = N3.frac (5559359888101947344518555567699881726541409) (5157996645597403915744849050722061006250000) := by simp only [q11EdgeS005G017082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5157996645597403915744849050722061006250000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5559359888101947344518555567699881726541409 : Int) * 1 * (5157996645597403915744849050722061006250000 : Int) = (5559359888101947344518555567699881726541409 : Int) * 5157996645597403915744849050722061006250000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P01LogArgument / pow2z q11EdgeS005G017082P01LogK) = N3.frac (5559359888101947344518555567699881726541409) (5157996645597403915744849050722061006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5157996645597403915744849050722061006250000 : Nat) := by decide +kernel
  have hInt17 : ((1185068789290 : Int)-1) * 5157996645597403915744849050722061006250000 < (5559359888101947344518555567699881726541409 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5559359888101947344518555567699881726541409 : Int) * 1099511627776 ≤ (1185068789290 : Int) * 5157996645597403915744849050722061006250000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G017082P01LogArgument / pow2z q11EdgeS005G017082P01LogK)) = N3.frac (1185068789290) 1099511627776 := root129_rup_cert (1185068789290 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P01LogUp = N3.frac (592534394645) (549755813888) := by simp only [q11EdgeS005G017082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1185068789290 : Int) * 549755813888 = (592534394645 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G017082P01LogArgument / pow2z q11EdgeS005G017082P01LogK)) = q11EdgeS005G017082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P01LogY_exact : logCoordinate q11EdgeS005G017082P01LogDown = q11EdgeS005G017082P01LogY := by
  have hBridge1 : q11EdgeS005G017082P01LogDown = N3.frac (1185068789289) (1099511627776) := by simp only [q11EdgeS005G017082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1185068789289 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (85557161513 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082P01LogDown - (1 : Rat)) = N3.frac (85557161513) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1185068789289 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2284580417065 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P01LogDown + (1 : Rat)) = N3.frac (2284580417065) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (85557161513 : Int) * 1099511627776 * (2284580417065 : Int) = (85557161513 : Int) * 1099511627776 * (2284580417065 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G017082P01LogDown - (1 : Rat)) / (q11EdgeS005G017082P01LogDown + (1 : Rat))) = N3.frac (85557161513) (2284580417065) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G017082P01LogDown = ((q11EdgeS005G017082P01LogDown - (1 : Rat)) / (q11EdgeS005G017082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G017082P01LogDown = N3.frac (85557161513) (2284580417065) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G017082P01LogY = N3.frac (85557161513) (2284580417065) := by simp only [q11EdgeS005G017082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (85557161513 : Int) * 2284580417065 = (85557161513 : Int) * 2284580417065 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G017082P01LogDown = q11EdgeS005G017082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G017082P01LogH0 : Rat := ((2685349932120560299051650916240137544154072533113143129524227149660708592755312626961674833711609031497974374526477092664010812 : Rat) / 2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125)
def q11EdgeS005G017082P01LogH1 : Rat := ((171565218231471741400331592729227632174379500215565230722531748204903849785559253574901905528739097223 : Rat) / 514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125)
def q11EdgeS005G017082P01LogH2 : Rat := ((19725919337511530881599359682770306105636668811531360159643299018544320909792 : Rat) / 98530782851802798530803571357382812281474652509123597345870631106157784953125)
def q11EdgeS005G017082P01LogH3 : Rat := ((2699821292803059889782198057382333793533179658152143 : Rat) / 18878132667080115744669750663033004083421589948983125)
def q11EdgeS005G017082P01LogH4 : Rat := ((57478264753381236891398996 : Rat) / 516711460521652044978208275)
def q11EdgeS005G017082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P01LogP1 : Rat := ((7320027886161568449169 : Rat) / 5219307682036889343214225)
def q11EdgeS005G017082P01LogP2 : Rat := ((53582808254183000102855811417234875736790561 : Rat) / 27241172679769286788845239051995676888054242350625)
def q11EdgeS005G017082P01LogP3 : Rat := ((392227650639467828131793647495058652343753465532597723178127493809 : Rat) / 142180061835213273493223046691750089872257795828461179431270751956937640625)
def q11EdgeS005G017082P01LogP4 : Rat := ((2871117340404541847359603930996205912529957113657630550194572908695002782890080778694721 : Rat) / 742081488969008585550804938208388806753468203964993695062036326632337948767489151942601325437890625)
def q11EdgeS005G017082P01LogP5 : Rat := ((21016658996203282819797641934169300564506495960868380720217539254725645595661148008089641960196647968057136849 : Rat) / 3873151616073319669228771296331293367462474325154615948861272004559604284278543644142497252570869653119517991404041494140625)
def q11EdgeS005G017082P01LogP6 : Rat := ((153842529926156427366393728499423662675009987744199662445881018114385190141292086639452819655288382087744920614469397864675333328481 : Rat) / 20215169983465070044133483949743151485751994345629772436305326843766543191852417471209012144835847764140446433046535206834025530753366794941650390625)
theorem q11EdgeS005G017082P01LogH6_exact : hsum (q11EdgeS005G017082P01LogY ^ 2) 6 0 = q11EdgeS005G017082P01LogH6 := by
  have hBridge1 : q11EdgeS005G017082P01LogY = N3.frac (85557161513) (2284580417065) := by simp only [q11EdgeS005G017082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85557161513 : Int) * (85557161513 : Int) * (5219307682036889343214225 : Int) = (7320027886161568449169 : Int) * 2284580417065 * 2284580417065 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) = N3.frac (7320027886161568449169) (5219307682036889343214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P01LogY ^ 2) = (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) := pow_two q11EdgeS005G017082P01LogY
  have hBridge8 : (q11EdgeS005G017082P01LogY ^ 2) = N3.frac (7320027886161568449169) (5219307682036889343214225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G017082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G017082P01LogH5_exact : hsum (q11EdgeS005G017082P01LogY ^ 2) 5 1 = q11EdgeS005G017082P01LogH5 := by
  have hBridge1 : q11EdgeS005G017082P01LogY = N3.frac (85557161513) (2284580417065) := by simp only [q11EdgeS005G017082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85557161513 : Int) * (85557161513 : Int) * (5219307682036889343214225 : Int) = (7320027886161568449169 : Int) * 2284580417065 * 2284580417065 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) = N3.frac (7320027886161568449169) (5219307682036889343214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P01LogY ^ 2) = (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) := pow_two q11EdgeS005G017082P01LogY
  have hBridge8 : (q11EdgeS005G017082P01LogY ^ 2) = N3.frac (7320027886161568449169) (5219307682036889343214225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7320027886161568449169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5219307682036889343214225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH6)) = q11EdgeS005G017082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P01LogY ^ 2) 5 0 q11EdgeS005G017082P01LogH6 q11EdgeS005G017082P01LogH5 q11EdgeS005G017082P01LogH6_exact hBridge32
theorem q11EdgeS005G017082P01LogH4_exact : hsum (q11EdgeS005G017082P01LogY ^ 2) 4 2 = q11EdgeS005G017082P01LogH4 := by
  have hBridge1 : q11EdgeS005G017082P01LogY = N3.frac (85557161513) (2284580417065) := by simp only [q11EdgeS005G017082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85557161513 : Int) * (85557161513 : Int) * (5219307682036889343214225 : Int) = (7320027886161568449169 : Int) * 2284580417065 * 2284580417065 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) = N3.frac (7320027886161568449169) (5219307682036889343214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P01LogY ^ 2) = (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) := pow_two q11EdgeS005G017082P01LogY
  have hBridge8 : (q11EdgeS005G017082P01LogY ^ 2) = N3.frac (7320027886161568449169) (5219307682036889343214225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P01LogH4 = N3.frac (57478264753381236891398996) (516711460521652044978208275) := by simp only [q11EdgeS005G017082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (57412384502405782775356475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7320027886161568449169 : Int) * (1 : Int) * (57412384502405782775356475 : Int) = (7320027886161568449169 : Int) * 5219307682036889343214225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH5) = N3.frac (7320027886161568449169) (57412384502405782775356475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57412384502405782775356475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (516711460521652044978208275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 57412384502405782775356475 + (7320027886161568449169 : Int) * 9) * (516711460521652044978208275 : Int) = (57478264753381236891398996 : Int) * 9 * 57412384502405782775356475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH5)) = N3.frac (57478264753381236891398996) (516711460521652044978208275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (516711460521652044978208275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (516711460521652044978208275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (57478264753381236891398996 : Int) * 516711460521652044978208275 = (57478264753381236891398996 : Int) * 516711460521652044978208275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH5)) = q11EdgeS005G017082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P01LogY ^ 2) 4 1 q11EdgeS005G017082P01LogH5 q11EdgeS005G017082P01LogH4 q11EdgeS005G017082P01LogH5_exact hBridge32
theorem q11EdgeS005G017082P01LogH3_exact : hsum (q11EdgeS005G017082P01LogY ^ 2) 3 3 = q11EdgeS005G017082P01LogH3 := by
  have hBridge1 : q11EdgeS005G017082P01LogY = N3.frac (85557161513) (2284580417065) := by simp only [q11EdgeS005G017082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85557161513 : Int) * (85557161513 : Int) * (5219307682036889343214225 : Int) = (7320027886161568449169 : Int) * 2284580417065 * 2284580417065 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) = N3.frac (7320027886161568449169) (5219307682036889343214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P01LogY ^ 2) = (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) := pow_two q11EdgeS005G017082P01LogY
  have hBridge8 : (q11EdgeS005G017082P01LogY ^ 2) = N3.frac (7320027886161568449169) (5219307682036889343214225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P01LogH3 = N3.frac (2699821292803059889782198057382333793533179658152143) (18878132667080115744669750663033004083421589948983125) := by simp only [q11EdgeS005G017082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P01LogH4 = N3.frac (57478264753381236891398996) (516711460521652044978208275) := by simp only [q11EdgeS005G017082P01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (516711460521652044978208275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2696876095297159392095678666147572011917369992711875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7320027886161568449169 : Int) * (57478264753381236891398996 : Int) * (2696876095297159392095678666147572011917369992711875 : Int) = (420742500842928240931341604965968802258523634324 : Int) * 5219307682036889343214225 * 516711460521652044978208275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH4) = N3.frac (420742500842928240931341604965968802258523634324) (2696876095297159392095678666147572011917369992711875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2696876095297159392095678666147572011917369992711875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18878132667080115744669750663033004083421589948983125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2696876095297159392095678666147572011917369992711875 + (420742500842928240931341604965968802258523634324 : Int) * 7) * (18878132667080115744669750663033004083421589948983125 : Int) = (2699821292803059889782198057382333793533179658152143 : Int) * 7 * 2696876095297159392095678666147572011917369992711875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH4)) = N3.frac (2699821292803059889782198057382333793533179658152143) (18878132667080115744669750663033004083421589948983125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18878132667080115744669750663033004083421589948983125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18878132667080115744669750663033004083421589948983125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2699821292803059889782198057382333793533179658152143 : Int) * 18878132667080115744669750663033004083421589948983125 = (2699821292803059889782198057382333793533179658152143 : Int) * 18878132667080115744669750663033004083421589948983125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH4)) = q11EdgeS005G017082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P01LogY ^ 2) 3 2 q11EdgeS005G017082P01LogH4 q11EdgeS005G017082P01LogH3 q11EdgeS005G017082P01LogH4_exact hBridge32
theorem q11EdgeS005G017082P01LogH2_exact : hsum (q11EdgeS005G017082P01LogY ^ 2) 2 4 = q11EdgeS005G017082P01LogH2 := by
  have hBridge1 : q11EdgeS005G017082P01LogY = N3.frac (85557161513) (2284580417065) := by simp only [q11EdgeS005G017082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85557161513 : Int) * (85557161513 : Int) * (5219307682036889343214225 : Int) = (7320027886161568449169 : Int) * 2284580417065 * 2284580417065 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) = N3.frac (7320027886161568449169) (5219307682036889343214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P01LogY ^ 2) = (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) := pow_two q11EdgeS005G017082P01LogY
  have hBridge8 : (q11EdgeS005G017082P01LogY ^ 2) = N3.frac (7320027886161568449169) (5219307682036889343214225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P01LogH2 = N3.frac (19725919337511530881599359682770306105636668811531360159643299018544320909792) (98530782851802798530803571357382812281474652509123597345870631106157784953125) := by simp only [q11EdgeS005G017082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P01LogH3 = N3.frac (2699821292803059889782198057382333793533179658152143) (18878132667080115744669750663033004083421589948983125) := by simp only [q11EdgeS005G017082P01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18878132667080115744669750663033004083421589948983125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (98530782851802798530803571357382812281474652509123597345870631106157784953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7320027886161568449169 : Int) * (2699821292803059889782198057382333793533179658152143 : Int) * (98530782851802798530803571357382812281474652509123597345870631106157784953125 : Int) = (19762767150971175438645411293743649341738309706640690469172797312763919167 : Int) * 5219307682036889343214225 * 18878132667080115744669750663033004083421589948983125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH3) = N3.frac (19762767150971175438645411293743649341738309706640690469172797312763919167) (98530782851802798530803571357382812281474652509123597345870631106157784953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (98530782851802798530803571357382812281474652509123597345870631106157784953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (98530782851802798530803571357382812281474652509123597345870631106157784953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 98530782851802798530803571357382812281474652509123597345870631106157784953125 + (19762767150971175438645411293743649341738309706640690469172797312763919167 : Int) * 5) * (98530782851802798530803571357382812281474652509123597345870631106157784953125 : Int) = (19725919337511530881599359682770306105636668811531360159643299018544320909792 : Int) * 5 * 98530782851802798530803571357382812281474652509123597345870631106157784953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH3)) = N3.frac (19725919337511530881599359682770306105636668811531360159643299018544320909792) (98530782851802798530803571357382812281474652509123597345870631106157784953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98530782851802798530803571357382812281474652509123597345870631106157784953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (98530782851802798530803571357382812281474652509123597345870631106157784953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19725919337511530881599359682770306105636668811531360159643299018544320909792 : Int) * 98530782851802798530803571357382812281474652509123597345870631106157784953125 = (19725919337511530881599359682770306105636668811531360159643299018544320909792 : Int) * 98530782851802798530803571357382812281474652509123597345870631106157784953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH3)) = q11EdgeS005G017082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P01LogY ^ 2) 2 3 q11EdgeS005G017082P01LogH3 q11EdgeS005G017082P01LogH2 q11EdgeS005G017082P01LogH3_exact hBridge32
theorem q11EdgeS005G017082P01LogH1_exact : hsum (q11EdgeS005G017082P01LogY ^ 2) 1 5 = q11EdgeS005G017082P01LogH1 := by
  have hBridge1 : q11EdgeS005G017082P01LogY = N3.frac (85557161513) (2284580417065) := by simp only [q11EdgeS005G017082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85557161513 : Int) * (85557161513 : Int) * (5219307682036889343214225 : Int) = (7320027886161568449169 : Int) * 2284580417065 * 2284580417065 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) = N3.frac (7320027886161568449169) (5219307682036889343214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P01LogY ^ 2) = (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) := pow_two q11EdgeS005G017082P01LogY
  have hBridge8 : (q11EdgeS005G017082P01LogY ^ 2) = N3.frac (7320027886161568449169) (5219307682036889343214225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P01LogH1 = N3.frac (171565218231471741400331592729227632174379500215565230722531748204903849785559253574901905528739097223) (514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125) := by simp only [q11EdgeS005G017082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P01LogH2 = N3.frac (19725919337511530881599359682770306105636668811531360159643299018544320909792) (98530782851802798530803571357382812281474652509123597345870631106157784953125) := by simp only [q11EdgeS005G017082P01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (98530782851802798530803571357382812281474652509123597345870631106157784953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7320027886161568449169 : Int) * (19725919337511530881599359682770306105636668811531360159643299018544320909792 : Int) * (514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125 : Int) = (144394279630758138095652003089817814328345099651687163201356752833783620269259476160999352586362848 : Int) * 5219307682036889343214225 * 98530782851802798530803571357382812281474652509123597345870631106157784953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH2) = N3.frac (144394279630758138095652003089817814328345099651687163201356752833783620269259476160999352586362848) (514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125 + (144394279630758138095652003089817814328345099651687163201356752833783620269259476160999352586362848 : Int) * 3) * (514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125 : Int) = (171565218231471741400331592729227632174379500215565230722531748204903849785559253574901905528739097223 : Int) * 3 * 514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH2)) = N3.frac (171565218231471741400331592729227632174379500215565230722531748204903849785559253574901905528739097223) (514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (171565218231471741400331592729227632174379500215565230722531748204903849785559253574901905528739097223 : Int) * 514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125 = (171565218231471741400331592729227632174379500215565230722531748204903849785559253574901905528739097223 : Int) * 514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH2)) = q11EdgeS005G017082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P01LogY ^ 2) 1 4 q11EdgeS005G017082P01LogH2 q11EdgeS005G017082P01LogH1 q11EdgeS005G017082P01LogH2_exact hBridge32
theorem q11EdgeS005G017082P01LogH0_exact : hsum (q11EdgeS005G017082P01LogY ^ 2) 0 6 = q11EdgeS005G017082P01LogH0 := by
  have hBridge1 : q11EdgeS005G017082P01LogY = N3.frac (85557161513) (2284580417065) := by simp only [q11EdgeS005G017082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (85557161513 : Int) * (85557161513 : Int) * (5219307682036889343214225 : Int) = (7320027886161568449169 : Int) * 2284580417065 * 2284580417065 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) = N3.frac (7320027886161568449169) (5219307682036889343214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P01LogY ^ 2) = (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) := pow_two q11EdgeS005G017082P01LogY
  have hBridge8 : (q11EdgeS005G017082P01LogY ^ 2) = N3.frac (7320027886161568449169) (5219307682036889343214225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P01LogH0 = N3.frac (2685349932120560299051650916240137544154072533113143129524227149660708592755312626961674833711609031497974374526477092664010812) (2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125) := by simp only [q11EdgeS005G017082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P01LogH1 = N3.frac (171565218231471741400331592729227632174379500215565230722531748204903849785559253574901905528739097223) (514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125) := by simp only [q11EdgeS005G017082P01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (7320027886161568449169 : Int) * (171565218231471741400331592729227632174379500215565230722531748204903849785559253574901905528739097223 : Int) * (2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125 : Int) = (1255862181749768276112407882551240502577825780994276963365650500902823750281881570924237679996361886148406483476337224557687 : Int) * 5219307682036889343214225 * 514262471855522949786707822178413443080153465347740630677991174356210198495869982296222718528458203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH1) = N3.frac (1255862181749768276112407882551240502577825780994276963365650500902823750281881570924237679996361886148406483476337224557687) (2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125 + (1255862181749768276112407882551240502577825780994276963365650500902823750281881570924237679996361886148406483476337224557687 : Int) * 1) * (2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125 : Int) = (2685349932120560299051650916240137544154072533113143129524227149660708592755312626961674833711609031497974374526477092664010812 : Int) * 1 * 2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH1)) = N3.frac (2685349932120560299051650916240137544154072533113143129524227149660708592755312626961674833711609031497974374526477092664010812) (2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2685349932120560299051650916240137544154072533113143129524227149660708592755312626961674833711609031497974374526477092664010812 : Int) * 2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125 = (2685349932120560299051650916240137544154072533113143129524227149660708592755312626961674833711609031497974374526477092664010812 : Int) * 2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P01LogY ^ 2) * q11EdgeS005G017082P01LogH1)) = q11EdgeS005G017082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P01LogY ^ 2) 0 5 q11EdgeS005G017082P01LogH1 q11EdgeS005G017082P01LogH0 q11EdgeS005G017082P01LogH1_exact hBridge32
theorem q11EdgeS005G017082P01LogP0_exact : (q11EdgeS005G017082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P01LogP0 := by
  have hBridge1 : q11EdgeS005G017082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G017082P01LogP1_exact : (q11EdgeS005G017082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P01LogP1 := by
  have hBridge1 : q11EdgeS005G017082P01LogP1 = N3.frac (7320027886161568449169) (5219307682036889343214225) := by simp only [q11EdgeS005G017082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P01LogY = N3.frac (85557161513) (2284580417065) := by simp only [q11EdgeS005G017082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85557161513 : Int) * (85557161513 : Int) * (5219307682036889343214225 : Int) = (7320027886161568449169 : Int) * 2284580417065 * 2284580417065 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) = N3.frac (7320027886161568449169) (5219307682036889343214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P01LogY ^ 2) = (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) := pow_two q11EdgeS005G017082P01LogY
  have hBridge10 : (q11EdgeS005G017082P01LogY ^ 2) = N3.frac (7320027886161568449169) (5219307682036889343214225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (7320027886161568449169 : Int) * (5219307682036889343214225 : Int) = (7320027886161568449169 : Int) * 1 * 5219307682036889343214225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P01LogP0 * (q11EdgeS005G017082P01LogY ^ 2)) = N3.frac (7320027886161568449169) (5219307682036889343214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7320027886161568449169 : Int) * 5219307682036889343214225 = (7320027886161568449169 : Int) * 5219307682036889343214225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P01LogP0 * (q11EdgeS005G017082P01LogY ^ 2)) = q11EdgeS005G017082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P01LogY ^ 2) 0 q11EdgeS005G017082P01LogP0 q11EdgeS005G017082P01LogP1 q11EdgeS005G017082P01LogP0_exact hBridge19
theorem q11EdgeS005G017082P01LogP2_exact : (q11EdgeS005G017082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P01LogP2 := by
  have hBridge1 : q11EdgeS005G017082P01LogP2 = N3.frac (53582808254183000102855811417234875736790561) (27241172679769286788845239051995676888054242350625) := by simp only [q11EdgeS005G017082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P01LogP1 = N3.frac (7320027886161568449169) (5219307682036889343214225) := by simp only [q11EdgeS005G017082P01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P01LogY = N3.frac (85557161513) (2284580417065) := by simp only [q11EdgeS005G017082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85557161513 : Int) * (85557161513 : Int) * (5219307682036889343214225 : Int) = (7320027886161568449169 : Int) * 2284580417065 * 2284580417065 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) = N3.frac (7320027886161568449169) (5219307682036889343214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P01LogY ^ 2) = (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) := pow_two q11EdgeS005G017082P01LogY
  have hBridge10 : (q11EdgeS005G017082P01LogY ^ 2) = N3.frac (7320027886161568449169) (5219307682036889343214225) := hBridge9.trans hBridge8
  have hInt11 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (27241172679769286788845239051995676888054242350625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7320027886161568449169 : Int) * (7320027886161568449169 : Int) * (27241172679769286788845239051995676888054242350625 : Int) = (53582808254183000102855811417234875736790561 : Int) * 5219307682036889343214225 * 5219307682036889343214225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P01LogP1 * (q11EdgeS005G017082P01LogY ^ 2)) = N3.frac (53582808254183000102855811417234875736790561) (27241172679769286788845239051995676888054242350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27241172679769286788845239051995676888054242350625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (27241172679769286788845239051995676888054242350625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (53582808254183000102855811417234875736790561 : Int) * 27241172679769286788845239051995676888054242350625 = (53582808254183000102855811417234875736790561 : Int) * 27241172679769286788845239051995676888054242350625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P01LogP1 * (q11EdgeS005G017082P01LogY ^ 2)) = q11EdgeS005G017082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P01LogY ^ 2) 1 q11EdgeS005G017082P01LogP1 q11EdgeS005G017082P01LogP2 q11EdgeS005G017082P01LogP1_exact hBridge19
theorem q11EdgeS005G017082P01LogP3_exact : (q11EdgeS005G017082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P01LogP3 := by
  have hBridge1 : q11EdgeS005G017082P01LogP3 = N3.frac (392227650639467828131793647495058652343753465532597723178127493809) (142180061835213273493223046691750089872257795828461179431270751956937640625) := by simp only [q11EdgeS005G017082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P01LogP2 = N3.frac (53582808254183000102855811417234875736790561) (27241172679769286788845239051995676888054242350625) := by simp only [q11EdgeS005G017082P01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P01LogY = N3.frac (85557161513) (2284580417065) := by simp only [q11EdgeS005G017082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85557161513 : Int) * (85557161513 : Int) * (5219307682036889343214225 : Int) = (7320027886161568449169 : Int) * 2284580417065 * 2284580417065 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) = N3.frac (7320027886161568449169) (5219307682036889343214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P01LogY ^ 2) = (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) := pow_two q11EdgeS005G017082P01LogY
  have hBridge10 : (q11EdgeS005G017082P01LogY ^ 2) = N3.frac (7320027886161568449169) (5219307682036889343214225) := hBridge9.trans hBridge8
  have hInt11 : (27241172679769286788845239051995676888054242350625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (142180061835213273493223046691750089872257795828461179431270751956937640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (53582808254183000102855811417234875736790561 : Int) * (7320027886161568449169 : Int) * (142180061835213273493223046691750089872257795828461179431270751956937640625 : Int) = (392227650639467828131793647495058652343753465532597723178127493809 : Int) * 27241172679769286788845239051995676888054242350625 * 5219307682036889343214225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P01LogP2 * (q11EdgeS005G017082P01LogY ^ 2)) = N3.frac (392227650639467828131793647495058652343753465532597723178127493809) (142180061835213273493223046691750089872257795828461179431270751956937640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (142180061835213273493223046691750089872257795828461179431270751956937640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (142180061835213273493223046691750089872257795828461179431270751956937640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (392227650639467828131793647495058652343753465532597723178127493809 : Int) * 142180061835213273493223046691750089872257795828461179431270751956937640625 = (392227650639467828131793647495058652343753465532597723178127493809 : Int) * 142180061835213273493223046691750089872257795828461179431270751956937640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P01LogP2 * (q11EdgeS005G017082P01LogY ^ 2)) = q11EdgeS005G017082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P01LogY ^ 2) 2 q11EdgeS005G017082P01LogP2 q11EdgeS005G017082P01LogP3 q11EdgeS005G017082P01LogP2_exact hBridge19
theorem q11EdgeS005G017082P01LogP4_exact : (q11EdgeS005G017082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P01LogP4 := by
  have hBridge1 : q11EdgeS005G017082P01LogP4 = N3.frac (2871117340404541847359603930996205912529957113657630550194572908695002782890080778694721) (742081488969008585550804938208388806753468203964993695062036326632337948767489151942601325437890625) := by simp only [q11EdgeS005G017082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P01LogP3 = N3.frac (392227650639467828131793647495058652343753465532597723178127493809) (142180061835213273493223046691750089872257795828461179431270751956937640625) := by simp only [q11EdgeS005G017082P01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P01LogY = N3.frac (85557161513) (2284580417065) := by simp only [q11EdgeS005G017082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85557161513 : Int) * (85557161513 : Int) * (5219307682036889343214225 : Int) = (7320027886161568449169 : Int) * 2284580417065 * 2284580417065 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) = N3.frac (7320027886161568449169) (5219307682036889343214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P01LogY ^ 2) = (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) := pow_two q11EdgeS005G017082P01LogY
  have hBridge10 : (q11EdgeS005G017082P01LogY ^ 2) = N3.frac (7320027886161568449169) (5219307682036889343214225) := hBridge9.trans hBridge8
  have hInt11 : (142180061835213273493223046691750089872257795828461179431270751956937640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (742081488969008585550804938208388806753468203964993695062036326632337948767489151942601325437890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (392227650639467828131793647495058652343753465532597723178127493809 : Int) * (7320027886161568449169 : Int) * (742081488969008585550804938208388806753468203964993695062036326632337948767489151942601325437890625 : Int) = (2871117340404541847359603930996205912529957113657630550194572908695002782890080778694721 : Int) * 142180061835213273493223046691750089872257795828461179431270751956937640625 * 5219307682036889343214225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P01LogP3 * (q11EdgeS005G017082P01LogY ^ 2)) = N3.frac (2871117340404541847359603930996205912529957113657630550194572908695002782890080778694721) (742081488969008585550804938208388806753468203964993695062036326632337948767489151942601325437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (742081488969008585550804938208388806753468203964993695062036326632337948767489151942601325437890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (742081488969008585550804938208388806753468203964993695062036326632337948767489151942601325437890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2871117340404541847359603930996205912529957113657630550194572908695002782890080778694721 : Int) * 742081488969008585550804938208388806753468203964993695062036326632337948767489151942601325437890625 = (2871117340404541847359603930996205912529957113657630550194572908695002782890080778694721 : Int) * 742081488969008585550804938208388806753468203964993695062036326632337948767489151942601325437890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P01LogP3 * (q11EdgeS005G017082P01LogY ^ 2)) = q11EdgeS005G017082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P01LogY ^ 2) 3 q11EdgeS005G017082P01LogP3 q11EdgeS005G017082P01LogP4 q11EdgeS005G017082P01LogP3_exact hBridge19
theorem q11EdgeS005G017082P01LogP5_exact : (q11EdgeS005G017082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P01LogP5 := by
  have hBridge1 : q11EdgeS005G017082P01LogP5 = N3.frac (21016658996203282819797641934169300564506495960868380720217539254725645595661148008089641960196647968057136849) (3873151616073319669228771296331293367462474325154615948861272004559604284278543644142497252570869653119517991404041494140625) := by simp only [q11EdgeS005G017082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P01LogP4 = N3.frac (2871117340404541847359603930996205912529957113657630550194572908695002782890080778694721) (742081488969008585550804938208388806753468203964993695062036326632337948767489151942601325437890625) := by simp only [q11EdgeS005G017082P01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P01LogY = N3.frac (85557161513) (2284580417065) := by simp only [q11EdgeS005G017082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85557161513 : Int) * (85557161513 : Int) * (5219307682036889343214225 : Int) = (7320027886161568449169 : Int) * 2284580417065 * 2284580417065 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) = N3.frac (7320027886161568449169) (5219307682036889343214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P01LogY ^ 2) = (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) := pow_two q11EdgeS005G017082P01LogY
  have hBridge10 : (q11EdgeS005G017082P01LogY ^ 2) = N3.frac (7320027886161568449169) (5219307682036889343214225) := hBridge9.trans hBridge8
  have hInt11 : (742081488969008585550804938208388806753468203964993695062036326632337948767489151942601325437890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3873151616073319669228771296331293367462474325154615948861272004559604284278543644142497252570869653119517991404041494140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2871117340404541847359603930996205912529957113657630550194572908695002782890080778694721 : Int) * (7320027886161568449169 : Int) * (3873151616073319669228771296331293367462474325154615948861272004559604284278543644142497252570869653119517991404041494140625 : Int) = (21016658996203282819797641934169300564506495960868380720217539254725645595661148008089641960196647968057136849 : Int) * 742081488969008585550804938208388806753468203964993695062036326632337948767489151942601325437890625 * 5219307682036889343214225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P01LogP4 * (q11EdgeS005G017082P01LogY ^ 2)) = N3.frac (21016658996203282819797641934169300564506495960868380720217539254725645595661148008089641960196647968057136849) (3873151616073319669228771296331293367462474325154615948861272004559604284278543644142497252570869653119517991404041494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3873151616073319669228771296331293367462474325154615948861272004559604284278543644142497252570869653119517991404041494140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3873151616073319669228771296331293367462474325154615948861272004559604284278543644142497252570869653119517991404041494140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (21016658996203282819797641934169300564506495960868380720217539254725645595661148008089641960196647968057136849 : Int) * 3873151616073319669228771296331293367462474325154615948861272004559604284278543644142497252570869653119517991404041494140625 = (21016658996203282819797641934169300564506495960868380720217539254725645595661148008089641960196647968057136849 : Int) * 3873151616073319669228771296331293367462474325154615948861272004559604284278543644142497252570869653119517991404041494140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P01LogP4 * (q11EdgeS005G017082P01LogY ^ 2)) = q11EdgeS005G017082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P01LogY ^ 2) 4 q11EdgeS005G017082P01LogP4 q11EdgeS005G017082P01LogP5 q11EdgeS005G017082P01LogP4_exact hBridge19
theorem q11EdgeS005G017082P01LogP6_exact : (q11EdgeS005G017082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P01LogP6 := by
  have hBridge1 : q11EdgeS005G017082P01LogP6 = N3.frac (153842529926156427366393728499423662675009987744199662445881018114385190141292086639452819655288382087744920614469397864675333328481) (20215169983465070044133483949743151485751994345629772436305326843766543191852417471209012144835847764140446433046535206834025530753366794941650390625) := by simp only [q11EdgeS005G017082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P01LogP5 = N3.frac (21016658996203282819797641934169300564506495960868380720217539254725645595661148008089641960196647968057136849) (3873151616073319669228771296331293367462474325154615948861272004559604284278543644142497252570869653119517991404041494140625) := by simp only [q11EdgeS005G017082P01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P01LogY = N3.frac (85557161513) (2284580417065) := by simp only [q11EdgeS005G017082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (85557161513 : Int) * (85557161513 : Int) * (5219307682036889343214225 : Int) = (7320027886161568449169 : Int) * 2284580417065 * 2284580417065 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) = N3.frac (7320027886161568449169) (5219307682036889343214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P01LogY ^ 2) = (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) := pow_two q11EdgeS005G017082P01LogY
  have hBridge10 : (q11EdgeS005G017082P01LogY ^ 2) = N3.frac (7320027886161568449169) (5219307682036889343214225) := hBridge9.trans hBridge8
  have hInt11 : (3873151616073319669228771296331293367462474325154615948861272004559604284278543644142497252570869653119517991404041494140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20215169983465070044133483949743151485751994345629772436305326843766543191852417471209012144835847764140446433046535206834025530753366794941650390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (21016658996203282819797641934169300564506495960868380720217539254725645595661148008089641960196647968057136849 : Int) * (7320027886161568449169 : Int) * (20215169983465070044133483949743151485751994345629772436305326843766543191852417471209012144835847764140446433046535206834025530753366794941650390625 : Int) = (153842529926156427366393728499423662675009987744199662445881018114385190141292086639452819655288382087744920614469397864675333328481 : Int) * 3873151616073319669228771296331293367462474325154615948861272004559604284278543644142497252570869653119517991404041494140625 * 5219307682036889343214225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P01LogP5 * (q11EdgeS005G017082P01LogY ^ 2)) = N3.frac (153842529926156427366393728499423662675009987744199662445881018114385190141292086639452819655288382087744920614469397864675333328481) (20215169983465070044133483949743151485751994345629772436305326843766543191852417471209012144835847764140446433046535206834025530753366794941650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20215169983465070044133483949743151485751994345629772436305326843766543191852417471209012144835847764140446433046535206834025530753366794941650390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20215169983465070044133483949743151485751994345629772436305326843766543191852417471209012144835847764140446433046535206834025530753366794941650390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (153842529926156427366393728499423662675009987744199662445881018114385190141292086639452819655288382087744920614469397864675333328481 : Int) * 20215169983465070044133483949743151485751994345629772436305326843766543191852417471209012144835847764140446433046535206834025530753366794941650390625 = (153842529926156427366393728499423662675009987744199662445881018114385190141292086639452819655288382087744920614469397864675333328481 : Int) * 20215169983465070044133483949743151485751994345629772436305326843766543191852417471209012144835847764140446433046535206834025530753366794941650390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P01LogP5 * (q11EdgeS005G017082P01LogY ^ 2)) = q11EdgeS005G017082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P01LogY ^ 2) 5 q11EdgeS005G017082P01LogP5 q11EdgeS005G017082P01LogP6 q11EdgeS005G017082P01LogP5_exact hBridge19
def q11EdgeS005G017082P01LogPositive : QI := ⟨((41195796039 : Rat) / 549755813888), ((5149474505 : Rat) / 68719476736)⟩
theorem q11EdgeS005G017082P01LogPositive_exact : logPos q11EdgeS005G017082P01LogArgument q11EdgeS005G017082P01LogK = q11EdgeS005G017082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G017082P01LogArgument q11EdgeS005G017082P01LogK q11EdgeS005G017082P01LogDown q11EdgeS005G017082P01LogUp q11EdgeS005G017082P01LogY q11EdgeS005G017082P01LogH0 q11EdgeS005G017082P01LogP6 q11EdgeS005G017082P01LogPositive
    q11EdgeS005G017082P01LogDown_exact q11EdgeS005G017082P01LogUp_exact q11EdgeS005G017082P01LogY_exact q11EdgeS005G017082P01LogH0_exact q11EdgeS005G017082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P01LogDown = N3.frac (1185068789289) (1099511627776) := by simp only [q11EdgeS005G017082P01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P01LogUp = N3.frac (592534394645) (549755813888) := by simp only [q11EdgeS005G017082P01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P01LogY = N3.frac (85557161513) (2284580417065) := by simp only [q11EdgeS005G017082P01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G017082P01LogH0 = N3.frac (2685349932120560299051650916240137544154072533113143129524227149660708592755312626961674833711609031497974374526477092664010812) (2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125) := by simp only [q11EdgeS005G017082P01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082P01LogP6 = N3.frac (153842529926156427366393728499423662675009987744199662445881018114385190141292086639452819655288382087744920614469397864675333328481) (20215169983465070044133483949743151485751994345629772436305326843766543191852417471209012144835847764140446433046535206834025530753366794941650390625) := by simp only [q11EdgeS005G017082P01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1185068789289 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G017082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2284580417065 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2284580417065 ≤ (85557161513 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G017082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6132028749742501041429193783323542505752863510887520739066154157046210210837906190387948823075299006666323421727876027715975887668017578125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (85557161513 : Int) * (2685349932120560299051650916240137544154072533113143129524227149660708592755312626961674833711609031497974374526477092664010812 : Int) * (6132028749742501041429193783323542505752863510887520739066154157046210210837906190387948823075299006666323421727876027715975887668017578125 : Int) = (229750917861362364094017678170051882558525152672278227435790581090020868220393224113768332208851551170981697893696953511949440484662278556 : Int) * 2284580417065 * 2684094069938810530775538508357586303651494707332148852560861499159805769005030745390750596031612669611825968043000755439453125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogH0) = N3.frac (229750917861362364094017678170051882558525152672278227435790581090020868220393224113768332208851551170981697893696953511949440484662278556) (6132028749742501041429193783323542505752863510887520739066154157046210210837906190387948823075299006666323421727876027715975887668017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (6132028749742501041429193783323542505752863510887520739066154157046210210837906190387948823075299006666323421727876027715975887668017578125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6132028749742501041429193783323542505752863510887520739066154157046210210837906190387948823075299006666323421727876027715975887668017578125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (229750917861362364094017678170051882558525152672278227435790581090020868220393224113768332208851551170981697893696953511949440484662278556 : Int) * (6132028749742501041429193783323542505752863510887520739066154157046210210837906190387948823075299006666323421727876027715975887668017578125 : Int) = (459501835722724728188035356340103765117050305344556454871581162180041736440786448227536664417703102341963395787393907023898880969324557112 : Int) * 1 * 6132028749742501041429193783323542505752863510887520739066154157046210210837906190387948823075299006666323421727876027715975887668017578125 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogH0)) = N3.frac (459501835722724728188035356340103765117050305344556454871581162180041736440786448227536664417703102341963395787393907023898880969324557112) (6132028749742501041429193783323542505752863510887520739066154157046210210837906190387948823075299006666323421727876027715975887668017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (20215169983465070044133483949743151485751994345629772436305326843766543191852417471209012144835847764140446433046535206834025530753366794941650390625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (46183181471864498875285912718435692520946765647294387272615464748413309340735532216303177595635731270962828863244745001382084085281384696040717981753482666015625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (85557161513 : Int) * (153842529926156427366393728499423662675009987744199662445881018114385190141292086639452819655288382087744920614469397864675333328481 : Int) * (46183181471864498875285912718435692520946765647294387272615464748413309340735532216303177595635731270962828863244745001382084085281384696040717981753482666015625 : Int) = (13162330180460701419489601457575461434899859150318641048802322888393332421613742347120454289190769090873648310957521477903884810891960799951753 : Int) * 2284580417065 * 20215169983465070044133483949743151485751994345629772436305326843766543191852417471209012144835847764140446433046535206834025530753366794941650390625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogP6) = N3.frac (13162330180460701419489601457575461434899859150318641048802322888393332421613742347120454289190769090873648310957521477903884810891960799951753) (46183181471864498875285912718435692520946765647294387272615464748413309340735532216303177595635731270962828863244745001382084085281384696040717981753482666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2284580417065 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (85557161513 : Int) * (85557161513 : Int) * (5219307682036889343214225 : Int) = (7320027886161568449169 : Int) * 2284580417065 * 2284580417065 := by decide +kernel
  have hBridge36 : (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) = N3.frac (7320027886161568449169) (5219307682036889343214225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G017082P01LogY ^ 2) = (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogY) := pow_two q11EdgeS005G017082P01LogY
  have hBridge38 : (q11EdgeS005G017082P01LogY ^ 2) = N3.frac (7320027886161568449169) (5219307682036889343214225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5219307682036889343214225 - (7320027886161568449169 : Int) * 1) * (5219307682036889343214225 : Int) = (5211987654150727774765056 : Int) * 1 * 5219307682036889343214225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G017082P01LogY ^ 2)) = N3.frac (5211987654150727774765056) (5219307682036889343214225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (46183181471864498875285912718435692520946765647294387272615464748413309340735532216303177595635731270962828863244745001382084085281384696040717981753482666015625 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5219307682036889343214225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (46118410012345221003254164727541353047409520572400779395504927081312357933268862012266921226858715174639023953914353897638448577527318527977818842726400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5211987654150727774765056 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (13162330180460701419489601457575461434899859150318641048802322888393332421613742347120454289190769090873648310957521477903884810891960799951753 : Int) * 5219307682036889343214225 * (46118410012345221003254164727541353047409520572400779395504927081312357933268862012266921226858715174639023953914353897638448577527318527977818842726400000000000 : Int) = (13162330180460701419489601457575461434899859150318641048802322888393332421613742347120454289190769090873648310957521477903884810891960799951753 : Int) * 46183181471864498875285912718435692520946765647294387272615464748413309340735532216303177595635731270962828863244745001382084085281384696040717981753482666015625 * (5211987654150727774765056 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogP6) / ((1 : Rat) - (q11EdgeS005G017082P01LogY ^ 2))) = N3.frac (13162330180460701419489601457575461434899859150318641048802322888393332421613742347120454289190769090873648310957521477903884810891960799951753) (46118410012345221003254164727541353047409520572400779395504927081312357933268862012266921226858715174639023953914353897638448577527318527977818842726400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (46118410012345221003254164727541353047409520572400779395504927081312357933268862012266921226858715174639023953914353897638448577527318527977818842726400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (23059205006172610501627082363770676523704760286200389697752463540656178966634431006133460613429357587319511976957176948819224288763659263988909421363200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (13162330180460701419489601457575461434899859150318641048802322888393332421613742347120454289190769090873648310957521477903884810891960799951753 : Int) * (23059205006172610501627082363770676523704760286200389697752463540656178966634431006133460613429357587319511976957176948819224288763659263988909421363200000000000 : Int) = (13162330180460701419489601457575461434899859150318641048802322888393332421613742347120454289190769090873648310957521477903884810891960799951753 : Int) * 1 * 46118410012345221003254164727541353047409520572400779395504927081312357933268862012266921226858715174639023953914353897638448577527318527977818842726400000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogP6) / ((1 : Rat) - (q11EdgeS005G017082P01LogY ^ 2)))) = N3.frac (13162330180460701419489601457575461434899859150318641048802322888393332421613742347120454289190769090873648310957521477903884810891960799951753) (23059205006172610501627082363770676523704760286200389697752463540656178966634431006133460613429357587319511976957176948819224288763659263988909421363200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G017082P01LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G017082P01LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G017082P01LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G017082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((592534394645 : Int) * 1099511627776 - (1185068789289 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G017082P01LogUp - q11EdgeS005G017082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1185068789289 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1185068789289 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1185068789289 : Int) = (1 : Int) * 1099511627776 * (1185068789289 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G017082P01LogUp - q11EdgeS005G017082P01LogDown) / q11EdgeS005G017082P01LogDown) = N3.frac (1) (1185068789289) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6132028749742501041429193783323542505752863510887520739066154157046210210837906190387948823075299006666323421727876027715975887668017578125 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (23059205006172610501627082363770676523704760286200389697752463540656178966634431006133460613429357587319511976957176948819224288763659263988909421363200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (232921262688612227289162448118895722461664245315155451492449126673294737036711424304378390034639975629490019969264413624436608977410699636251610316800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((459501835722724728188035356340103765117050305344556454871581162180041736440786448227536664417703102341963395787393907023898880969324557112 : Int) * 23059205006172610501627082363770676523704760286200389697752463540656178966634431006133460613429357587319511976957176948819224288763659263988909421363200000000000 - (13162330180460701419489601457575461434899859150318641048802322888393332421613742347120454289190769090873648310957521477903884810891960799951753 : Int) * 6132028749742501041429193783323542505752863510887520739066154157046210210837906190387948823075299006666323421727876027715975887668017578125) * (232921262688612227289162448118895722461664245315155451492449126673294737036711424304378390034639975629490019969264413624436608977410699636251610316800000000000 : Int) = (17453888778451448988532518938058811737865382841243715497117493304367795046190945695576989055678778690229085554586669628422437216055257131733283647496884635101 : Int) * 6132028749742501041429193783323542505752863510887520739066154157046210210837906190387948823075299006666323421727876027715975887668017578125 * 23059205006172610501627082363770676523704760286200389697752463540656178966634431006133460613429357587319511976957176948819224288763659263988909421363200000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogP6) / ((1 : Rat) - (q11EdgeS005G017082P01LogY ^ 2))))) = N3.frac (17453888778451448988532518938058811737865382841243715497117493304367795046190945695576989055678778690229085554586669628422437216055257131733283647496884635101) (232921262688612227289162448118895722461664245315155451492449126673294737036711424304378390034639975629490019969264413624436608977410699636251610316800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G017082P01LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (232921262688612227289162448118895722461664245315155451492449126673294737036711424304378390034639975629490019969264413624436608977410699636251610316800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (232921262688612227289162448118895722461664245315155451492449126673294737036711424304378390034639975629490019969264413624436608977410699636251610316800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((17453888778451448988532518938058811737865382841243715497117493304367795046190945695576989055678778690229085554586669628422437216055257131733283647496884635101 : Int) * 1 + (0 : Int) * 232921262688612227289162448118895722461664245315155451492449126673294737036711424304378390034639975629490019969264413624436608977410699636251610316800000000000) * (232921262688612227289162448118895722461664245315155451492449126673294737036711424304378390034639975629490019969264413624436608977410699636251610316800000000000 : Int) = (17453888778451448988532518938058811737865382841243715497117493304367795046190945695576989055678778690229085554586669628422437216055257131733283647496884635101 : Int) * 232921262688612227289162448118895722461664245315155451492449126673294737036711424304378390034639975629490019969264413624436608977410699636251610316800000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogP6) / ((1 : Rat) - (q11EdgeS005G017082P01LogY ^ 2))))) + ((q11EdgeS005G017082P01LogK : Rat) * L2.lo)) = N3.frac (17453888778451448988532518938058811737865382841243715497117493304367795046190945695576989055678778690229085554586669628422437216055257131733283647496884635101) (232921262688612227289162448118895722461664245315155451492449126673294737036711424304378390034639975629490019969264413624436608977410699636251610316800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6132028749742501041429193783323542505752863510887520739066154157046210210837906190387948823075299006666323421727876027715975887668017578125 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (23059205006172610501627082363770676523704760286200389697752463540656178966634431006133460613429357587319511976957176948819224288763659263988909421363200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (658834428747788871475059496107733614962993151034296848507213244018747970475269457318098874669410216780557485055919341394834979678961693256825983467520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((459501835722724728188035356340103765117050305344556454871581162180041736440786448227536664417703102341963395787393907023898880969324557112 : Int) * 23059205006172610501627082363770676523704760286200389697752463540656178966634431006133460613429357587319511976957176948819224288763659263988909421363200000000000 + (13162330180460701419489601457575461434899859150318641048802322888393332421613742347120454289190769090873648310957521477903884810891960799951753 : Int) * 6132028749742501041429193783323542505752863510887520739066154157046210210837906190387948823075299006666323421727876027715975887668017578125) * (658834428747788871475059496107733614962993151034296848507213244018747970475269457318098874669410216780557485055919341394834979678961693256825983467520000000000 : Int) = (49369571116191242176839421022549291457939309040972877257552861079134108776501411447108193135419536702102515665303384998889083037271811767124705796746090822243 : Int) * 6132028749742501041429193783323542505752863510887520739066154157046210210837906190387948823075299006666323421727876027715975887668017578125 * 23059205006172610501627082363770676523704760286200389697752463540656178966634431006133460613429357587319511976957176948819224288763659263988909421363200000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogP6) / ((1 : Rat) - (q11EdgeS005G017082P01LogY ^ 2))))) = N3.frac (49369571116191242176839421022549291457939309040972877257552861079134108776501411447108193135419536702102515665303384998889083037271811767124705796746090822243) (658834428747788871475059496107733614962993151034296848507213244018747970475269457318098874669410216780557485055919341394834979678961693256825983467520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (658834428747788871475059496107733614962993151034296848507213244018747970475269457318098874669410216780557485055919341394834979678961693256825983467520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1185068789289 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (139752757613167336373497468871337433476998547189093270895469476003976842222026854582627034020783985377694011981558648174661965386446419781750966190080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((49369571116191242176839421022549291457939309040972877257552861079134108776501411447108193135419536702102515665303384998889083037271811767124705796746090822243 : Int) * 1185068789289 + (1 : Int) * 658834428747788871475059496107733614962993151034296848507213244018747970475269457318098874669410216780557485055919341394834979678961693256825983467520000000000) * (139752757613167336373497468871337433476998547189093270895469476003976842222026854582627034020783985377694011981558648174661965386446419781750966190080000000000 : Int) = (10472333267188797523491515779647168135490111127870245760535247102426070049383582929796228442731688695266807716507139039131271951239897131408546033181291992597 : Int) * 658834428747788871475059496107733614962993151034296848507213244018747970475269457318098874669410216780557485055919341394834979678961693256825983467520000000000 * 1185068789289 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogP6) / ((1 : Rat) - (q11EdgeS005G017082P01LogY ^ 2))))) + ((q11EdgeS005G017082P01LogUp - q11EdgeS005G017082P01LogDown) / q11EdgeS005G017082P01LogDown)) = N3.frac (10472333267188797523491515779647168135490111127870245760535247102426070049383582929796228442731688695266807716507139039131271951239897131408546033181291992597) (139752757613167336373497468871337433476998547189093270895469476003976842222026854582627034020783985377694011981558648174661965386446419781750966190080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G017082P01LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (139752757613167336373497468871337433476998547189093270895469476003976842222026854582627034020783985377694011981558648174661965386446419781750966190080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (139752757613167336373497468871337433476998547189093270895469476003976842222026854582627034020783985377694011981558648174661965386446419781750966190080000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((10472333267188797523491515779647168135490111127870245760535247102426070049383582929796228442731688695266807716507139039131271951239897131408546033181291992597 : Int) * 1 + (0 : Int) * 139752757613167336373497468871337433476998547189093270895469476003976842222026854582627034020783985377694011981558648174661965386446419781750966190080000000000) * (139752757613167336373497468871337433476998547189093270895469476003976842222026854582627034020783985377694011981558648174661965386446419781750966190080000000000 : Int) = (10472333267188797523491515779647168135490111127870245760535247102426070049383582929796228442731688695266807716507139039131271951239897131408546033181291992597 : Int) * 139752757613167336373497468871337433476998547189093270895469476003976842222026854582627034020783985377694011981558648174661965386446419781750966190080000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogP6) / ((1 : Rat) - (q11EdgeS005G017082P01LogY ^ 2))))) + ((q11EdgeS005G017082P01LogUp - q11EdgeS005G017082P01LogDown) / q11EdgeS005G017082P01LogDown)) + ((q11EdgeS005G017082P01LogK : Rat) * L2.hi)) = N3.frac (10472333267188797523491515779647168135490111127870245760535247102426070049383582929796228442731688695266807716507139039131271951239897131408546033181291992597) (139752757613167336373497468871337433476998547189093270895469476003976842222026854582627034020783985377694011981558648174661965386446419781750966190080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (232921262688612227289162448118895722461664245315155451492449126673294737036711424304378390034639975629490019969264413624436608977410699636251610316800000000000 : Nat) := by decide +kernel
  have hInt113 : (82391592078 : Int) * 232921262688612227289162448118895722461664245315155451492449126673294737036711424304378390034639975629490019969264413624436608977410699636251610316800000000000 ≤ (17453888778451448988532518938058811737865382841243715497117493304367795046190945695576989055678778690229085554586669628422437216055257131733283647496884635101 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (17453888778451448988532518938058811737865382841243715497117493304367795046190945695576989055678778690229085554586669628422437216055257131733283647496884635101 : Int) * 1099511627776 < ((82391592078 : Int)+1) * 232921262688612227289162448118895722461664245315155451492449126673294737036711424304378390034639975629490019969264413624436608977410699636251610316800000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogP6) / ((1 : Rat) - (q11EdgeS005G017082P01LogY ^ 2))))) + ((q11EdgeS005G017082P01LogK : Rat) * L2.lo))) = N3.frac (82391592078) 1099511627776 := root129_rdn_cert (82391592078 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (139752757613167336373497468871337433476998547189093270895469476003976842222026854582627034020783985377694011981558648174661965386446419781750966190080000000000 : Nat) := by decide +kernel
  have hInt117 : ((82391592080 : Int)-1) * 139752757613167336373497468871337433476998547189093270895469476003976842222026854582627034020783985377694011981558648174661965386446419781750966190080000000000 < (10472333267188797523491515779647168135490111127870245760535247102426070049383582929796228442731688695266807716507139039131271951239897131408546033181291992597 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (10472333267188797523491515779647168135490111127870245760535247102426070049383582929796228442731688695266807716507139039131271951239897131408546033181291992597 : Int) * 1099511627776 ≤ (82391592080 : Int) * 139752757613167336373497468871337433476998547189093270895469476003976842222026854582627034020783985377694011981558648174661965386446419781750966190080000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogP6) / ((1 : Rat) - (q11EdgeS005G017082P01LogY ^ 2))))) + ((q11EdgeS005G017082P01LogUp - q11EdgeS005G017082P01LogDown) / q11EdgeS005G017082P01LogDown)) + ((q11EdgeS005G017082P01LogK : Rat) * L2.hi))) = N3.frac (82391592080) 1099511627776 := root129_rup_cert (82391592080 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G017082P01LogPositive.lo = N3.frac (41195796039) (549755813888) := by simp only [q11EdgeS005G017082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G017082P01LogPositive.hi = N3.frac (5149474505) (68719476736) := by simp only [q11EdgeS005G017082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (82391592078 : Int) * 549755813888 = (41195796039 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogP6) / ((1 : Rat) - (q11EdgeS005G017082P01LogY ^ 2))))) + ((q11EdgeS005G017082P01LogK : Rat) * L2.lo))) = q11EdgeS005G017082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (82391592080 : Int) * 68719476736 = (5149474505 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P01LogY * q11EdgeS005G017082P01LogP6) / ((1 : Rat) - (q11EdgeS005G017082P01LogY ^ 2))))) + ((q11EdgeS005G017082P01LogUp - q11EdgeS005G017082P01LogDown) / q11EdgeS005G017082P01LogDown)) + ((q11EdgeS005G017082P01LogK : Rat) * L2.hi))) = q11EdgeS005G017082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G017082P01LogValue : QI := ⟨((41195796039 : Rat) / 549755813888), ((5149474505 : Rat) / 68719476736)⟩
theorem q11EdgeS005G017082P01LogValue_exact : logI q11EdgeS005G017082P01LogArgument = q11EdgeS005G017082P01LogValue := by
  refine q11LogI082_exact q11EdgeS005G017082P01LogArgument q11EdgeS005G017082P01LogK q11EdgeS005G017082P01LogPositive q11EdgeS005G017082P01LogValue q11EdgeS005G017082P01LogK_exact q11EdgeS005G017082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P01LogArgument = N3.frac (5559359888101947344518555567699881726541409) (5157996645597403915744849050722061006250000) := by simp only [q11EdgeS005G017082P01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (5157996645597403915744849050722061006250000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 5157996645597403915744849050722061006250000 < (5559359888101947344518555567699881726541409 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G017082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P01LogPositive.lo = N3.frac (41195796039) (549755813888) := by simp only [q11EdgeS005G017082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G017082P01LogPositive.hi = N3.frac (5149474505) (68719476736) := by simp only [q11EdgeS005G017082P01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G017082P01LogValue.lo = N3.frac (41195796039) (549755813888) := by simp only [q11EdgeS005G017082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G017082P01LogValue.hi = N3.frac (5149474505) (68719476736) := by simp only [q11EdgeS005G017082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (41195796039 : Int) * 549755813888 = (41195796039 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082P01LogPositive.lo = q11EdgeS005G017082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5149474505 : Int) * 68719476736 = (5149474505 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G017082P01LogPositive.hi = q11EdgeS005G017082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G017082P01AtanMagnitude : Rat := ((405081551385267821903 : Rat) / 2322771797837500000000)
def q11EdgeS005G017082P01AtanReduced : Rat := ((405081551385267821903 : Rat) / 2322771797837500000000)
def q11EdgeS005G017082P01AtanRatio : Rat := ((-702445592296428712388 : Rat) / 9696168742735267821903)
def q11EdgeS005G017082P01AtanDown : Rat := ((-9956859213 : Rat) / 137438953472)
def q11EdgeS005G017082P01AtanUp : Rat := ((-79654873703 : Rat) / 1099511627776)
def q11EdgeS005G017082P01AtanIndex : Nat := 1
theorem q11EdgeS005G017082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G017082P01AtanArgument = q11EdgeS005G017082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G017082P01AtanArgument = N3.frac (405081551385267821903) (2322771797837500000000) := by simp only [q11EdgeS005G017082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2322771797837500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2322771797837500000000 ≤ (405081551385267821903 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G017082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082P01AtanMagnitude = N3.frac (405081551385267821903) (2322771797837500000000) := by simp only [q11EdgeS005G017082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (405081551385267821903 : Int) * 2322771797837500000000 = (405081551385267821903 : Int) * 2322771797837500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082P01AtanArgument = q11EdgeS005G017082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082P01AtanMagnitude = q11EdgeS005G017082P01AtanReduced := by
  have hBridge1 : q11EdgeS005G017082P01AtanMagnitude = N3.frac (405081551385267821903) (2322771797837500000000) := by simp only [q11EdgeS005G017082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2322771797837500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (405081551385267821903 : Int) * 1 ≤ (1 : Int) * 2322771797837500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082P01AtanReduced = N3.frac (405081551385267821903) (2322771797837500000000) := by simp only [q11EdgeS005G017082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (405081551385267821903 : Int) * 2322771797837500000000 = (405081551385267821903 : Int) * 2322771797837500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082P01AtanMagnitude = q11EdgeS005G017082P01AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082P01AtanIndex_exact : atIdx q11EdgeS005G017082P01AtanReduced = q11EdgeS005G017082P01AtanIndex := by
  have hBridge1 : q11EdgeS005G017082P01AtanReduced = N3.frac (405081551385267821903) (2322771797837500000000) := by simp only [q11EdgeS005G017082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2322771797837500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2322771797837500000000 ≤ (405081551385267821903 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2322771797837500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (405081551385267821903 : Int) * 8 < (3 : Int) * 2322771797837500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G017082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G017082P01AtanIndex]
theorem q11EdgeS005G017082P01AtanRatio_exact : (q11EdgeS005G017082P01AtanReduced - (q11EdgeS005G017082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082P01AtanReduced * ((q11EdgeS005G017082P01AtanIndex : Rat) / 4)) = q11EdgeS005G017082P01AtanRatio := by
  have hBridge1 : q11EdgeS005G017082P01AtanReduced = N3.frac (405081551385267821903) (2322771797837500000000) := by simp only [q11EdgeS005G017082P01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G017082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G017082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G017082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G017082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((405081551385267821903 : Int) * 4 - (1 : Int) * 2322771797837500000000) * (2322771797837500000000 : Int) = (-175611398074107178097 : Int) * 2322771797837500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G017082P01AtanReduced - ((q11EdgeS005G017082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-175611398074107178097) (2322771797837500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9291087191350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (405081551385267821903 : Int) * (1 : Int) * (9291087191350000000000 : Int) = (405081551385267821903 : Int) * 2322771797837500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P01AtanReduced * ((q11EdgeS005G017082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (405081551385267821903) (9291087191350000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9291087191350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9291087191350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 9291087191350000000000 + (405081551385267821903 : Int) * 1) * (9291087191350000000000 : Int) = (9696168742735267821903 : Int) * 1 * 9291087191350000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G017082P01AtanReduced * ((q11EdgeS005G017082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9696168742735267821903) (9291087191350000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2322771797837500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9291087191350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9696168742735267821903 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9696168742735267821903 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-175611398074107178097 : Int) * 9291087191350000000000 * (9696168742735267821903 : Int) = (-702445592296428712388 : Int) * 2322771797837500000000 * (9696168742735267821903 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G017082P01AtanReduced - ((q11EdgeS005G017082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P01AtanReduced * ((q11EdgeS005G017082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-702445592296428712388) (9696168742735267821903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G017082P01AtanRatio = N3.frac (-702445592296428712388) (9696168742735267821903) := by simp only [q11EdgeS005G017082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (9696168742735267821903 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (9696168742735267821903 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-702445592296428712388 : Int) * 9696168742735267821903 = (-702445592296428712388 : Int) * 9696168742735267821903 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082P01AtanReduced - ((q11EdgeS005G017082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P01AtanReduced * ((q11EdgeS005G017082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082P01AtanDown_exact : rdn q11EdgeS005G017082P01AtanRatio = q11EdgeS005G017082P01AtanDown := by
  have hBridge1 : q11EdgeS005G017082P01AtanRatio = N3.frac (-702445592296428712388) (9696168742735267821903) := by simp only [q11EdgeS005G017082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (9696168742735267821903 : Nat) := by decide +kernel
  have hInt3 : (-79654873704 : Int) * 9696168742735267821903 ≤ (-702445592296428712388 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-702445592296428712388 : Int) * 1099511627776 < ((-79654873704 : Int)+1) * 9696168742735267821903 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G017082P01AtanRatio) = N3.frac (-79654873704) 1099511627776 := root129_rdn_cert (-79654873704 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P01AtanDown = N3.frac (-9956859213) (137438953472) := by simp only [q11EdgeS005G017082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-79654873704 : Int) * 137438953472 = (-9956859213 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G017082P01AtanRatio) = q11EdgeS005G017082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G017082P01AtanUp_exact : rup q11EdgeS005G017082P01AtanRatio = q11EdgeS005G017082P01AtanUp := by
  have hBridge1 : q11EdgeS005G017082P01AtanRatio = N3.frac (-702445592296428712388) (9696168742735267821903) := by simp only [q11EdgeS005G017082P01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (9696168742735267821903 : Nat) := by decide +kernel
  have hInt3 : ((-79654873703 : Int)-1) * 9696168742735267821903 < (-702445592296428712388 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-702445592296428712388 : Int) * 1099511627776 ≤ (-79654873703 : Int) * 9696168742735267821903 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G017082P01AtanRatio) = N3.frac (-79654873703) 1099511627776 := root129_rup_cert (-79654873703 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P01AtanUp = N3.frac (-79654873703) (1099511627776) := by simp only [q11EdgeS005G017082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-79654873703 : Int) * 1099511627776 = (-79654873703 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G017082P01AtanRatio) = q11EdgeS005G017082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G017082P01AtanH0 : Rat := ((132039243413549980650191880357775853794549151009098632324522491152069270273439866142049078066149683882542537006739 : Rat) / (55 * 2 ^ 370))
def q11EdgeS005G017082P01AtanH1 : Rat := ((6980343033484098128424267219342918110335727381761106815767960368763778513060763136242417647 : Rat) / (165 * 2 ^ 296))
def q11EdgeS005G017082P01AtanH2 : Rat := ((73863044507611653537114236986212163353339327424599541102296040392419 : Rat) / (55 * 2 ^ 222))
def q11EdgeS005G017082P01AtanH3 : Rat := ((3908978106041949416888473004631766060891659255 : Rat) / (77 * 2 ^ 148))
def q11EdgeS005G017082P01AtanH4 : Rat := ((206891873837776862588303 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G017082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P01AtanP1 : Rat := ((99139045387502979369 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G017082P01AtanP2 : Rat := ((9828550320345375768753284229851639638161 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G017082P01AtanP3 : Rat := ((974393096302077155892313926634808459182620064882124608100409 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G017082P01AtanP4 : Rat := ((96600401399561188645119959858360494699725995786161372823457185799024999007461921 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G017082P01AtanP5 : Rat := ((9576871578802103011913314739999231577782771923706619112684370387415747480660106692509207250316107849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G017082P01AtanP6 : Rat := ((949441906121149006412823427267205082265553059130497866525994334665949887637317880317418510672149044228652163539425967281 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G017082P01AtanH6_exact : hsum (-q11EdgeS005G017082P01AtanDown ^ 2) 6 0 = q11EdgeS005G017082P01AtanH6 := by
  have hBridge1 : q11EdgeS005G017082P01AtanDown = N3.frac (-9956859213) (137438953472) := by simp only [q11EdgeS005G017082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9956859213 : Int) * (-9956859213 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99139045387502979369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P01AtanDown ^ 2) = (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) := pow_two q11EdgeS005G017082P01AtanDown
  have hBridge8 : (q11EdgeS005G017082P01AtanDown ^ 2) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P01AtanDown ^ 2)) = N3.frac (-99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G017082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G017082P01AtanH5_exact : hsum (-q11EdgeS005G017082P01AtanDown ^ 2) 5 1 = q11EdgeS005G017082P01AtanH5 := by
  have hBridge1 : q11EdgeS005G017082P01AtanDown = N3.frac (-9956859213) (137438953472) := by simp only [q11EdgeS005G017082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9956859213 : Int) * (-9956859213 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99139045387502979369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P01AtanDown ^ 2) = (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) := pow_two q11EdgeS005G017082P01AtanDown
  have hBridge8 : (q11EdgeS005G017082P01AtanDown ^ 2) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P01AtanDown ^ 2)) = N3.frac (-99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-99139045387502979369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH6)) = q11EdgeS005G017082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P01AtanDown ^ 2) 5 0 q11EdgeS005G017082P01AtanH6 q11EdgeS005G017082P01AtanH5 q11EdgeS005G017082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5bb040c0c3a5fb01 : q11EdgeS005G017082P01AtanH4 = N3.frac (206891873837776862588303) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P01AtanH4_exact : hsum (-q11EdgeS005G017082P01AtanDown ^ 2) 4 2 = q11EdgeS005G017082P01AtanH4 := by
  have hBridge1 : q11EdgeS005G017082P01AtanDown = N3.frac (-9956859213) (137438953472) := by simp only [q11EdgeS005G017082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9956859213 : Int) * (-9956859213 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99139045387502979369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P01AtanDown ^ 2) = (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) := pow_two q11EdgeS005G017082P01AtanDown
  have hBridge8 : (q11EdgeS005G017082P01AtanDown ^ 2) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P01AtanDown ^ 2)) = N3.frac (-99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P01AtanH4 = N3.frac (206891873837776862588303) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5bb040c0c3a5fb01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-99139045387502979369 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-99139045387502979369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH5) = N3.frac (-99139045387502979369) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-99139045387502979369 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206891873837776862588303 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH5)) = N3.frac (206891873837776862588303) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206891873837776862588303 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206891873837776862588303 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH5)) = q11EdgeS005G017082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P01AtanDown ^ 2) 4 1 q11EdgeS005G017082P01AtanH5 q11EdgeS005G017082P01AtanH4 q11EdgeS005G017082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_07d68ddd14f5a62f : q11EdgeS005G017082P01AtanH3 = N3.frac (3908978106041949416888473004631766060891659255) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P01AtanH3_exact : hsum (-q11EdgeS005G017082P01AtanDown ^ 2) 3 3 = q11EdgeS005G017082P01AtanH3 := by
  have hBridge1 : q11EdgeS005G017082P01AtanDown = N3.frac (-9956859213) (137438953472) := by simp only [q11EdgeS005G017082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9956859213 : Int) * (-9956859213 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99139045387502979369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P01AtanDown ^ 2) = (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) := pow_two q11EdgeS005G017082P01AtanDown
  have hBridge8 : (q11EdgeS005G017082P01AtanDown ^ 2) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P01AtanDown ^ 2)) = N3.frac (-99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P01AtanH3 = N3.frac (3908978106041949416888473004631766060891659255) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_07d68ddd14f5a62f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P01AtanH4 = N3.frac (206891873837776862588303) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5bb040c0c3a5fb01
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-99139045387502979369 : Int) * (206891873837776862588303 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-2279006985634322288830487336335080594413423 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH4) = N3.frac (-2279006985634322288830487336335080594413423) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-2279006985634322288830487336335080594413423 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3908978106041949416888473004631766060891659255 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH4)) = N3.frac (3908978106041949416888473004631766060891659255) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3908978106041949416888473004631766060891659255 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3908978106041949416888473004631766060891659255 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH4)) = q11EdgeS005G017082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P01AtanDown ^ 2) 3 2 q11EdgeS005G017082P01AtanH4 q11EdgeS005G017082P01AtanH3 q11EdgeS005G017082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2dbb17b215ffde22 : q11EdgeS005G017082P01AtanH2 = N3.frac (73863044507611653537114236986212163353339327424599541102296040392419) (((55 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P01AtanH2_exact : hsum (-q11EdgeS005G017082P01AtanDown ^ 2) 2 4 = q11EdgeS005G017082P01AtanH2 := by
  have hBridge1 : q11EdgeS005G017082P01AtanDown = N3.frac (-9956859213) (137438953472) := by simp only [q11EdgeS005G017082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9956859213 : Int) * (-9956859213 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99139045387502979369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P01AtanDown ^ 2) = (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) := pow_two q11EdgeS005G017082P01AtanDown
  have hBridge8 : (q11EdgeS005G017082P01AtanDown ^ 2) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P01AtanDown ^ 2)) = N3.frac (-99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P01AtanH2 = N3.frac (73863044507611653537114236986212163353339327424599541102296040392419) (((55 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2dbb17b215ffde22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P01AtanH3 = N3.frac (3908978106041949416888473004631766060891659255) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_07d68ddd14f5a62f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-99139045387502979369 : Int) * (3908978106041949416888473004631766060891659255 : Int) * (((11 * 2 ^ 222 : Nat) : Int) : Int) = (-55361765410521179644010900618364199832563947477406644147777558585 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH3) = N3.frac (-55361765410521179644010900618364199832563947477406644147777558585) (((11 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 222 : Nat) : Int) + (-55361765410521179644010900618364199832563947477406644147777558585 : Int) * 5) * (((55 * 2 ^ 222 : Nat) : Int) : Int) = (73863044507611653537114236986212163353339327424599541102296040392419 : Int) * 5 * ((11 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH3)) = N3.frac (73863044507611653537114236986212163353339327424599541102296040392419) (((55 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (73863044507611653537114236986212163353339327424599541102296040392419 : Int) * ((55 * 2 ^ 222 : Nat) : Int) = (73863044507611653537114236986212163353339327424599541102296040392419 : Int) * ((55 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH3)) = q11EdgeS005G017082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P01AtanDown ^ 2) 2 3 q11EdgeS005G017082P01AtanH3 q11EdgeS005G017082P01AtanH2 q11EdgeS005G017082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a401cfcb8a9cd7ed : q11EdgeS005G017082P01AtanH1 = N3.frac (6980343033484098128424267219342918110335727381761106815767960368763778513060763136242417647) (((165 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P01AtanH1_exact : hsum (-q11EdgeS005G017082P01AtanDown ^ 2) 1 5 = q11EdgeS005G017082P01AtanH1 := by
  have hBridge1 : q11EdgeS005G017082P01AtanDown = N3.frac (-9956859213) (137438953472) := by simp only [q11EdgeS005G017082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9956859213 : Int) * (-9956859213 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99139045387502979369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P01AtanDown ^ 2) = (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) := pow_two q11EdgeS005G017082P01AtanDown
  have hBridge8 : (q11EdgeS005G017082P01AtanDown ^ 2) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P01AtanDown ^ 2)) = N3.frac (-99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P01AtanH1 = N3.frac (6980343033484098128424267219342918110335727381761106815767960368763778513060763136242417647) (((165 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a401cfcb8a9cd7ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P01AtanH2 = N3.frac (73863044507611653537114236986212163353339327424599541102296040392419) (((55 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2dbb17b215ffde22
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-99139045387502979369 : Int) * (73863044507611653537114236986212163353339327424599541102296040392419 : Int) * (((55 * 2 ^ 296 : Nat) : Int) : Int) = (-7322711721899264374504944854773106092898407155183015264590808630635734958568930421003611 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((55 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH2) = N3.frac (-7322711721899264374504944854773106092898407155183015264590808630635734958568930421003611) (((55 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 296 : Nat) : Int) + (-7322711721899264374504944854773106092898407155183015264590808630635734958568930421003611 : Int) * 3) * (((165 * 2 ^ 296 : Nat) : Int) : Int) = (6980343033484098128424267219342918110335727381761106815767960368763778513060763136242417647 : Int) * 3 * ((55 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH2)) = N3.frac (6980343033484098128424267219342918110335727381761106815767960368763778513060763136242417647) (((165 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (6980343033484098128424267219342918110335727381761106815767960368763778513060763136242417647 : Int) * ((165 * 2 ^ 296 : Nat) : Int) = (6980343033484098128424267219342918110335727381761106815767960368763778513060763136242417647 : Int) * ((165 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH2)) = q11EdgeS005G017082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P01AtanDown ^ 2) 1 4 q11EdgeS005G017082P01AtanH2 q11EdgeS005G017082P01AtanH1 q11EdgeS005G017082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e674fa2dba8d35c4 : q11EdgeS005G017082P01AtanH0 = N3.frac (132039243413549980650191880357775853794549151009098632324522491152069270273439866142049078066149683882542537006739) (((55 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P01AtanH0_exact : hsum (-q11EdgeS005G017082P01AtanDown ^ 2) 0 6 = q11EdgeS005G017082P01AtanH0 := by
  have hBridge1 : q11EdgeS005G017082P01AtanDown = N3.frac (-9956859213) (137438953472) := by simp only [q11EdgeS005G017082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9956859213 : Int) * (-9956859213 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99139045387502979369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P01AtanDown ^ 2) = (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) := pow_two q11EdgeS005G017082P01AtanDown
  have hBridge8 : (q11EdgeS005G017082P01AtanDown ^ 2) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P01AtanDown ^ 2)) = N3.frac (-99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P01AtanH0 = N3.frac (132039243413549980650191880357775853794549151009098632324522491152069270273439866142049078066149683882542537006739) (((55 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e674fa2dba8d35c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P01AtanH1 = N3.frac (6980343033484098128424267219342918110335727381761106815767960368763778513060763136242417647) (((165 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a401cfcb8a9cd7ed
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-99139045387502979369 : Int) * (6980343033484098128424267219342918110335727381761106815767960368763778513060763136242417647 : Int) * (((55 * 2 ^ 370 : Nat) : Int) : Int) = (-230674848272306744543666853399607587249290145417942793712136364624742021014881393826449522880489472216040841581 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((165 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH1) = N3.frac (-230674848272306744543666853399607587249290145417942793712136364624742021014881393826449522880489472216040841581) (((55 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 370 : Nat) : Int) + (-230674848272306744543666853399607587249290145417942793712136364624742021014881393826449522880489472216040841581 : Int) * 1) * (((55 * 2 ^ 370 : Nat) : Int) : Int) = (132039243413549980650191880357775853794549151009098632324522491152069270273439866142049078066149683882542537006739 : Int) * 1 * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH1)) = N3.frac (132039243413549980650191880357775853794549151009098632324522491152069270273439866142049078066149683882542537006739) (((55 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (132039243413549980650191880357775853794549151009098632324522491152069270273439866142049078066149683882542537006739 : Int) * ((55 * 2 ^ 370 : Nat) : Int) = (132039243413549980650191880357775853794549151009098632324522491152069270273439866142049078066149683882542537006739 : Int) * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P01AtanDown ^ 2)) * q11EdgeS005G017082P01AtanH1)) = q11EdgeS005G017082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P01AtanDown ^ 2) 0 5 q11EdgeS005G017082P01AtanH1 q11EdgeS005G017082P01AtanH0 q11EdgeS005G017082P01AtanH1_exact hBridge33
theorem q11EdgeS005G017082P01AtanP0_exact : (q11EdgeS005G017082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P01AtanP0 := by
  have hBridge1 : q11EdgeS005G017082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7bea68817d535f85 : q11EdgeS005G017082P01AtanP1 = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P01AtanP1_exact : (q11EdgeS005G017082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P01AtanP1 := by
  have hBridge1 : q11EdgeS005G017082P01AtanP1 = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7bea68817d535f85
  have hBridge2 : q11EdgeS005G017082P01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P01AtanDown = N3.frac (-9956859213) (137438953472) := by simp only [q11EdgeS005G017082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9956859213 : Int) * (-9956859213 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99139045387502979369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P01AtanDown ^ 2) = (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) := pow_two q11EdgeS005G017082P01AtanDown
  have hBridge10 : (q11EdgeS005G017082P01AtanDown ^ 2) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (99139045387502979369 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99139045387502979369 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P01AtanP0 * (q11EdgeS005G017082P01AtanDown ^ 2)) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99139045387502979369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (99139045387502979369 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P01AtanP0 * (q11EdgeS005G017082P01AtanDown ^ 2)) = q11EdgeS005G017082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P01AtanDown ^ 2) 0 q11EdgeS005G017082P01AtanP0 q11EdgeS005G017082P01AtanP1 q11EdgeS005G017082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_90fbdd7a64e103f5 : q11EdgeS005G017082P01AtanP2 = N3.frac (9828550320345375768753284229851639638161) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P01AtanP2_exact : (q11EdgeS005G017082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P01AtanP2 := by
  have hBridge1 : q11EdgeS005G017082P01AtanP2 = N3.frac (9828550320345375768753284229851639638161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_90fbdd7a64e103f5
  have hBridge2 : q11EdgeS005G017082P01AtanP1 = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7bea68817d535f85
  have hBridge3 : q11EdgeS005G017082P01AtanDown = N3.frac (-9956859213) (137438953472) := by simp only [q11EdgeS005G017082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9956859213 : Int) * (-9956859213 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99139045387502979369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P01AtanDown ^ 2) = (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) := pow_two q11EdgeS005G017082P01AtanDown
  have hBridge10 : (q11EdgeS005G017082P01AtanDown ^ 2) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99139045387502979369 : Int) * (99139045387502979369 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (9828550320345375768753284229851639638161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P01AtanP1 * (q11EdgeS005G017082P01AtanDown ^ 2)) = N3.frac (9828550320345375768753284229851639638161) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9828550320345375768753284229851639638161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (9828550320345375768753284229851639638161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P01AtanP1 * (q11EdgeS005G017082P01AtanDown ^ 2)) = q11EdgeS005G017082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P01AtanDown ^ 2) 1 q11EdgeS005G017082P01AtanP1 q11EdgeS005G017082P01AtanP2 q11EdgeS005G017082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_15e16bb0fe1aeebc : q11EdgeS005G017082P01AtanP3 = N3.frac (974393096302077155892313926634808459182620064882124608100409) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P01AtanP3_exact : (q11EdgeS005G017082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P01AtanP3 := by
  have hBridge1 : q11EdgeS005G017082P01AtanP3 = N3.frac (974393096302077155892313926634808459182620064882124608100409) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_15e16bb0fe1aeebc
  have hBridge2 : q11EdgeS005G017082P01AtanP2 = N3.frac (9828550320345375768753284229851639638161) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_90fbdd7a64e103f5
  have hBridge3 : q11EdgeS005G017082P01AtanDown = N3.frac (-9956859213) (137438953472) := by simp only [q11EdgeS005G017082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9956859213 : Int) * (-9956859213 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99139045387502979369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P01AtanDown ^ 2) = (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) := pow_two q11EdgeS005G017082P01AtanDown
  have hBridge10 : (q11EdgeS005G017082P01AtanDown ^ 2) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9828550320345375768753284229851639638161 : Int) * (99139045387502979369 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (974393096302077155892313926634808459182620064882124608100409 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P01AtanP2 * (q11EdgeS005G017082P01AtanDown ^ 2)) = N3.frac (974393096302077155892313926634808459182620064882124608100409) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (974393096302077155892313926634808459182620064882124608100409 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (974393096302077155892313926634808459182620064882124608100409 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P01AtanP2 * (q11EdgeS005G017082P01AtanDown ^ 2)) = q11EdgeS005G017082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P01AtanDown ^ 2) 2 q11EdgeS005G017082P01AtanP2 q11EdgeS005G017082P01AtanP3 q11EdgeS005G017082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7b738e835ca73314 : q11EdgeS005G017082P01AtanP4 = N3.frac (96600401399561188645119959858360494699725995786161372823457185799024999007461921) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P01AtanP4_exact : (q11EdgeS005G017082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P01AtanP4 := by
  have hBridge1 : q11EdgeS005G017082P01AtanP4 = N3.frac (96600401399561188645119959858360494699725995786161372823457185799024999007461921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7b738e835ca73314
  have hBridge2 : q11EdgeS005G017082P01AtanP3 = N3.frac (974393096302077155892313926634808459182620064882124608100409) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_15e16bb0fe1aeebc
  have hBridge3 : q11EdgeS005G017082P01AtanDown = N3.frac (-9956859213) (137438953472) := by simp only [q11EdgeS005G017082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9956859213 : Int) * (-9956859213 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99139045387502979369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P01AtanDown ^ 2) = (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) := pow_two q11EdgeS005G017082P01AtanDown
  have hBridge10 : (q11EdgeS005G017082P01AtanDown ^ 2) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (974393096302077155892313926634808459182620064882124608100409 : Int) * (99139045387502979369 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (96600401399561188645119959858360494699725995786161372823457185799024999007461921 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P01AtanP3 * (q11EdgeS005G017082P01AtanDown ^ 2)) = N3.frac (96600401399561188645119959858360494699725995786161372823457185799024999007461921) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96600401399561188645119959858360494699725995786161372823457185799024999007461921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (96600401399561188645119959858360494699725995786161372823457185799024999007461921 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P01AtanP3 * (q11EdgeS005G017082P01AtanDown ^ 2)) = q11EdgeS005G017082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P01AtanDown ^ 2) 3 q11EdgeS005G017082P01AtanP3 q11EdgeS005G017082P01AtanP4 q11EdgeS005G017082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c896ce351c8dc59b : q11EdgeS005G017082P01AtanP5 = N3.frac (9576871578802103011913314739999231577782771923706619112684370387415747480660106692509207250316107849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P01AtanP5_exact : (q11EdgeS005G017082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P01AtanP5 := by
  have hBridge1 : q11EdgeS005G017082P01AtanP5 = N3.frac (9576871578802103011913314739999231577782771923706619112684370387415747480660106692509207250316107849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c896ce351c8dc59b
  have hBridge2 : q11EdgeS005G017082P01AtanP4 = N3.frac (96600401399561188645119959858360494699725995786161372823457185799024999007461921) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_7b738e835ca73314
  have hBridge3 : q11EdgeS005G017082P01AtanDown = N3.frac (-9956859213) (137438953472) := by simp only [q11EdgeS005G017082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9956859213 : Int) * (-9956859213 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99139045387502979369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P01AtanDown ^ 2) = (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) := pow_two q11EdgeS005G017082P01AtanDown
  have hBridge10 : (q11EdgeS005G017082P01AtanDown ^ 2) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96600401399561188645119959858360494699725995786161372823457185799024999007461921 : Int) * (99139045387502979369 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (9576871578802103011913314739999231577782771923706619112684370387415747480660106692509207250316107849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P01AtanP4 * (q11EdgeS005G017082P01AtanDown ^ 2)) = N3.frac (9576871578802103011913314739999231577782771923706619112684370387415747480660106692509207250316107849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9576871578802103011913314739999231577782771923706619112684370387415747480660106692509207250316107849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (9576871578802103011913314739999231577782771923706619112684370387415747480660106692509207250316107849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P01AtanP4 * (q11EdgeS005G017082P01AtanDown ^ 2)) = q11EdgeS005G017082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P01AtanDown ^ 2) 4 q11EdgeS005G017082P01AtanP4 q11EdgeS005G017082P01AtanP5 q11EdgeS005G017082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1b704e642c6ce3e3 : q11EdgeS005G017082P01AtanP6 = N3.frac (949441906121149006412823427267205082265553059130497866525994334665949887637317880317418510672149044228652163539425967281) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P01AtanP6_exact : (q11EdgeS005G017082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P01AtanP6 := by
  have hBridge1 : q11EdgeS005G017082P01AtanP6 = N3.frac (949441906121149006412823427267205082265553059130497866525994334665949887637317880317418510672149044228652163539425967281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_1b704e642c6ce3e3
  have hBridge2 : q11EdgeS005G017082P01AtanP5 = N3.frac (9576871578802103011913314739999231577782771923706619112684370387415747480660106692509207250316107849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c896ce351c8dc59b
  have hBridge3 : q11EdgeS005G017082P01AtanDown = N3.frac (-9956859213) (137438953472) := by simp only [q11EdgeS005G017082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9956859213 : Int) * (-9956859213 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (99139045387502979369 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P01AtanDown ^ 2) = (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanDown) := pow_two q11EdgeS005G017082P01AtanDown
  have hBridge10 : (q11EdgeS005G017082P01AtanDown ^ 2) = N3.frac (99139045387502979369) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9576871578802103011913314739999231577782771923706619112684370387415747480660106692509207250316107849 : Int) * (99139045387502979369 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (949441906121149006412823427267205082265553059130497866525994334665949887637317880317418510672149044228652163539425967281 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P01AtanP5 * (q11EdgeS005G017082P01AtanDown ^ 2)) = N3.frac (949441906121149006412823427267205082265553059130497866525994334665949887637317880317418510672149044228652163539425967281) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (949441906121149006412823427267205082265553059130497866525994334665949887637317880317418510672149044228652163539425967281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (949441906121149006412823427267205082265553059130497866525994334665949887637317880317418510672149044228652163539425967281 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P01AtanP5 * (q11EdgeS005G017082P01AtanDown ^ 2)) = q11EdgeS005G017082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P01AtanDown ^ 2) 5 q11EdgeS005G017082P01AtanP5 q11EdgeS005G017082P01AtanP6 q11EdgeS005G017082P01AtanP5_exact hBridge19
def q11EdgeS005G017082P01AtanSeries : QI := ⟨((-322840807546451779174927639691914428446888072965473904707281555285732333409062179780053500071242925252469005529857378939532215820814738512917516059 : Rat) / (715 * 2 ^ 481)), ((-322840807542390663607899729305942913783891128589160888387629411736919021168567116015081793385145712636937731962994117949522171251739719215377592549 : Rat) / (715 * 2 ^ 481))⟩
def q11EdgeS005G017082P01AtanShifted : QI := ⟨((73506216727474265276642156056535063965095864305774262912476022574150490319361782714308382052345711890898142172724996442498089005392987323268790526772397250660821 : Rat) / (68187713623046875 * 2 ^ 481)), ((73506216727861563438716827920079075314273063903468800261613627691646516332922292650593426709015494747751183728284617111627188812377148913751588599629563969713707 : Rat) / (68187713623046875 * 2 ^ 481))⟩
def q11EdgeS005G017082P01AtanPositive : QI := ⟨((73506216727474265276642156056535063965095864305774262912476022574150490319361782714308382052345711890898142172724996442498089005392987323268790526772397250660821 : Rat) / (68187713623046875 * 2 ^ 481)), ((73506216727861563438716827920079075314273063903468800261613627691646516332922292650593426709015494747751183728284617111627188812377148913751588599629563969713707 : Rat) / (68187713623046875 * 2 ^ 481))⟩
def q11EdgeS005G017082P01AtanValue : QI := ⟨((94920465359 : Rat) / 549755813888), ((5932529085 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_10c1338bff27d017 : q11EdgeS005G017082P01AtanSeries.lo = N3.frac (-322840807546451779174927639691914428446888072965473904707281555285732333409062179780053500071242925252469005529857378939532215820814738512917516059) (((715 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_58182bf1e578823e : q11EdgeS005G017082P01AtanSeries.hi = N3.frac (-322840807542390663607899729305942913783891128589160888387629411736919021168567116015081793385145712636937731962994117949522171251739719215377592549) (((715 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P01AtanSeries_exact : atser q11EdgeS005G017082P01AtanRatio = q11EdgeS005G017082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G017082P01AtanRatio q11EdgeS005G017082P01AtanDown q11EdgeS005G017082P01AtanUp q11EdgeS005G017082P01AtanH0 q11EdgeS005G017082P01AtanP6 q11EdgeS005G017082P01AtanSeries
    q11EdgeS005G017082P01AtanDown_exact q11EdgeS005G017082P01AtanUp_exact q11EdgeS005G017082P01AtanH0_exact q11EdgeS005G017082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P01AtanDown = N3.frac (-9956859213) (137438953472) := by simp only [q11EdgeS005G017082P01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P01AtanUp = N3.frac (-79654873703) (1099511627776) := by simp only [q11EdgeS005G017082P01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P01AtanH0 = N3.frac (132039243413549980650191880357775853794549151009098632324522491152069270273439866142049078066149683882542537006739) (((55 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e674fa2dba8d35c4
  have hBridge7 : q11EdgeS005G017082P01AtanP6 = N3.frac (949441906121149006412823427267205082265553059130497866525994334665949887637317880317418510672149044228652163539425967281) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_1b704e642c6ce3e3
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-9956859213 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-9956859213 : Int) * (132039243413549980650191880357775853794549151009098632324522491152069270273439866142049078066149683882542537006739 : Int) * (((55 * 2 ^ 407 : Nat) : Int) : Int) = (-1314696157259754693872834754158114246043197723406271964086121371853191897736286760397948129641098703402931269459942655236407 : Int) * 137438953472 * ((55 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanH0) = N3.frac (-1314696157259754693872834754158114246043197723406271964086121371853191897736286760397948129641098703402931269459942655236407) (((55 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G017082P01AtanDown) = N3.frac (9956859213) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-9956859213) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (9956859213 : Int) * (949441906121149006412823427267205082265553059130497866525994334665949887637317880317418510672149044228652163539425967281 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (9453459390170643578647317023127706336116194889343831451596190995104468416117943339248119862362726033537199773109916131053261409853 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G017082P01AtanDown) * q11EdgeS005G017082P01AtanP6) = N3.frac (9453459390170643578647317023127706336116194889343831451596190995104468416117943339248119862362726033537199773109916131053261409853) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (9453459390170643578647317023127706336116194889343831451596190995104468416117943339248119862362726033537199773109916131053261409853 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (9453459390170643578647317023127706336116194889343831451596190995104468416117943339248119862362726033537199773109916131053261409853 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G017082P01AtanDown) * q11EdgeS005G017082P01AtanP6) / (13 : Rat)) = N3.frac (9453459390170643578647317023127706336116194889343831451596190995104468416117943339248119862362726033537199773109916131053261409853) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-1314696157259754693872834754158114246043197723406271964086121371853191897736286760397948129641098703402931269459942655236407 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (9453459390170643578647317023127706336116194889343831451596190995104468416117943339248119862362726033537199773109916131053261409853 : Int) * ((55 * 2 ^ 407 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (-322840807546451779174927639691914428446888072965473904707281555285732333409062179780053500071242925252469005529857378939532215820814738512917516059 : Int) * ((55 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanH0) - (((-q11EdgeS005G017082P01AtanDown) * q11EdgeS005G017082P01AtanP6) / (13 : Rat))) = N3.frac (-322840807546451779174927639691914428446888072965473904707281555285732333409062179780053500071242925252469005529857378939532215820814738512917516059) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-1314696157259754693872834754158114246043197723406271964086121371853191897736286760397948129641098703402931269459942655236407 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (9453459390170643578647317023127706336116194889343831451596190995104468416117943339248119862362726033537199773109916131053261409853 : Int) * ((55 * 2 ^ 407 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (-322840807546450739294394720921120777242015528917776931925843727464272657828052718288527727097475607959284145629993689847557173730040322654162432229 : Int) * ((55 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanH0) + (((-q11EdgeS005G017082P01AtanDown) * q11EdgeS005G017082P01AtanP6) / (13 : Rat))) = N3.frac (-322840807546450739294394720921120777242015528917776931925843727464272657828052718288527727097475607959284145629993689847557173730040322654162432229) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-79654873703 : Int) * 137438953472 - (-9956859213 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G017082P01AtanUp - q11EdgeS005G017082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-322840807546450739294394720921120777242015528917776931925843727464272657828052718288527727097475607959284145629993689847557173730040322654162432229 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 481 : Nat) : Int)) * (((715 * 2 ^ 481 : Nat) : Int) : Int) = (-322840807542390663607899729305942913783891128589160888387629411736919021168567116015081793385145712636937731962994117949522171251739719215377592549 : Int) * ((715 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanH0) + (((-q11EdgeS005G017082P01AtanDown) * q11EdgeS005G017082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P01AtanUp - q11EdgeS005G017082P01AtanDown)) = N3.frac (-322840807542390663607899729305942913783891128589160888387629411736919021168567116015081793385145712636937731962994117949522171251739719215377592549) (((715 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G017082P01AtanSeries.lo = N3.frac (-322840807546451779174927639691914428446888072965473904707281555285732333409062179780053500071242925252469005529857378939532215820814738512917516059) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_10c1338bff27d017
  have hBridge53 : q11EdgeS005G017082P01AtanSeries.hi = N3.frac (-322840807542390663607899729305942913783891128589160888387629411736919021168567116015081793385145712636937731962994117949522171251739719215377592549) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_58182bf1e578823e
  have hInt54 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-322840807546451779174927639691914428446888072965473904707281555285732333409062179780053500071242925252469005529857378939532215820814738512917516059 : Int) * ((715 * 2 ^ 481 : Nat) : Int) = (-322840807546451779174927639691914428446888072965473904707281555285732333409062179780053500071242925252469005529857378939532215820814738512917516059 : Int) * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanH0) - (((-q11EdgeS005G017082P01AtanDown) * q11EdgeS005G017082P01AtanP6) / (13 : Rat))) = q11EdgeS005G017082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-322840807542390663607899729305942913783891128589160888387629411736919021168567116015081793385145712636937731962994117949522171251739719215377592549 : Int) * ((715 * 2 ^ 481 : Nat) : Int) = (-322840807542390663607899729305942913783891128589160888387629411736919021168567116015081793385145712636937731962994117949522171251739719215377592549 : Int) * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G017082P01AtanDown * q11EdgeS005G017082P01AtanH0) + (((-q11EdgeS005G017082P01AtanDown) * q11EdgeS005G017082P01AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P01AtanUp - q11EdgeS005G017082P01AtanDown)) = q11EdgeS005G017082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_773e0381041f533c : q11EdgeS005G017082P01AtanShifted.lo = N3.frac (73506216727474265276642156056535063965095864305774262912476022574150490319361782714308382052345711890898142172724996442498089005392987323268790526772397250660821) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34f46e04be273bac : q11EdgeS005G017082P01AtanShifted.hi = N3.frac (73506216727861563438716827920079075314273063903468800261613627691646516332922292650593426709015494747751183728284617111627188812377148913751588599629563969713707) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P01AtanShifted_exact : atanS q11EdgeS005G017082P01AtanReduced = q11EdgeS005G017082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G017082P01AtanReduced q11EdgeS005G017082P01AtanRatio q11EdgeS005G017082P01AtanIndex q11EdgeS005G017082P01AtanSeries q11EdgeS005G017082P01AtanShifted
    q11EdgeS005G017082P01AtanIndex_exact q11EdgeS005G017082P01AtanRatio_exact q11EdgeS005G017082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082P01AtanSeries.lo = N3.frac (-322840807546451779174927639691914428446888072965473904707281555285732333409062179780053500071242925252469005529857378939532215820814738512917516059) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_10c1338bff27d017
  have hBridge9 : q11EdgeS005G017082P01AtanSeries.hi = N3.frac (-322840807542390663607899729305942913783891128589160888387629411736919021168567116015081793385145712636937731962994117949522171251739719215377592549) (((715 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_58182bf1e578823e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 481 : Nat) : Int) + (-322840807546451779174927639691914428446888072965473904707281555285732333409062179780053500071242925252469005529857378939532215820814738512917516059 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) = (73506216727474265276642156056535063965095864305774262912476022574150490319361782714308382052345711890898142172724996442498089005392987323268790526772397250660821 : Int) * 1000000000000000000000 * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G017082P01AtanSeries.lo) = N3.frac (73506216727474265276642156056535063965095864305774262912476022574150490319361782714308382052345711890898142172724996442498089005392987323268790526772397250660821) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 481 : Nat) : Int) + (-322840807542390663607899729305942913783891128589160888387629411736919021168567116015081793385145712636937731962994117949522171251739719215377592549 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) = (73506216727861563438716827920079075314273063903468800261613627691646516332922292650593426709015494747751183728284617111627188812377148913751588599629563969713707 : Int) * 1000000000000000000000 * ((715 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G017082P01AtanSeries.hi) = N3.frac (73506216727861563438716827920079075314273063903468800261613627691646516332922292650593426709015494747751183728284617111627188812377148913751588599629563969713707) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G017082P01AtanShifted.lo = N3.frac (73506216727474265276642156056535063965095864305774262912476022574150490319361782714308382052345711890898142172724996442498089005392987323268790526772397250660821) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_773e0381041f533c
  have hBridge21 : q11EdgeS005G017082P01AtanShifted.hi = N3.frac (73506216727861563438716827920079075314273063903468800261613627691646516332922292650593426709015494747751183728284617111627188812377148913751588599629563969713707) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_34f46e04be273bac
  have hInt22 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (73506216727474265276642156056535063965095864305774262912476022574150490319361782714308382052345711890898142172724996442498089005392987323268790526772397250660821 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) = (73506216727474265276642156056535063965095864305774262912476022574150490319361782714308382052345711890898142172724996442498089005392987323268790526772397250660821 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G017082P01AtanSeries.lo) = q11EdgeS005G017082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (73506216727861563438716827920079075314273063903468800261613627691646516332922292650593426709015494747751183728284617111627188812377148913751588599629563969713707 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) = (73506216727861563438716827920079075314273063903468800261613627691646516332922292650593426709015494747751183728284617111627188812377148913751588599629563969713707 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G017082P01AtanSeries.hi) = q11EdgeS005G017082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G017082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_31528aead1e2d88b : q11EdgeS005G017082P01AtanPositive.lo = N3.frac (73506216727474265276642156056535063965095864305774262912476022574150490319361782714308382052345711890898142172724996442498089005392987323268790526772397250660821) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a30c2d84a23713e4 : q11EdgeS005G017082P01AtanPositive.hi = N3.frac (73506216727861563438716827920079075314273063903468800261613627691646516332922292650593426709015494747751183728284617111627188812377148913751588599629563969713707) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G017082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P01AtanPositive_exact : atanP q11EdgeS005G017082P01AtanMagnitude = q11EdgeS005G017082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082P01AtanMagnitude q11EdgeS005G017082P01AtanReduced q11EdgeS005G017082P01AtanShifted q11EdgeS005G017082P01AtanPositive
    q11EdgeS005G017082P01AtanReduced_exact q11EdgeS005G017082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P01AtanMagnitude = N3.frac (405081551385267821903) (2322771797837500000000) := by simp only [q11EdgeS005G017082P01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2322771797837500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (405081551385267821903 : Int) * 1 ≤ (1 : Int) * 2322771797837500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082P01AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P01AtanShifted.lo = N3.frac (73506216727474265276642156056535063965095864305774262912476022574150490319361782714308382052345711890898142172724996442498089005392987323268790526772397250660821) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_773e0381041f533c
  have hBridge10 : q11EdgeS005G017082P01AtanShifted.hi = N3.frac (73506216727861563438716827920079075314273063903468800261613627691646516332922292650593426709015494747751183728284617111627188812377148913751588599629563969713707) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_34f46e04be273bac
  have hBridge11 : q11EdgeS005G017082P01AtanPositive.lo = N3.frac (73506216727474265276642156056535063965095864305774262912476022574150490319361782714308382052345711890898142172724996442498089005392987323268790526772397250660821) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_31528aead1e2d88b
  have hBridge12 : q11EdgeS005G017082P01AtanPositive.hi = N3.frac (73506216727861563438716827920079075314273063903468800261613627691646516332922292650593426709015494747751183728284617111627188812377148913751588599629563969713707) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a30c2d84a23713e4
  have hInt13 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (73506216727474265276642156056535063965095864305774262912476022574150490319361782714308382052345711890898142172724996442498089005392987323268790526772397250660821 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) = (73506216727474265276642156056535063965095864305774262912476022574150490319361782714308382052345711890898142172724996442498089005392987323268790526772397250660821 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G017082P01AtanShifted.lo = q11EdgeS005G017082P01AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : (((68187713623046875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt19 : (73506216727861563438716827920079075314273063903468800261613627691646516332922292650593426709015494747751183728284617111627188812377148913751588599629563969713707 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) = (73506216727861563438716827920079075314273063903468800261613627691646516332922292650593426709015494747751183728284617111627188812377148913751588599629563969713707 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G017082P01AtanShifted.hi = q11EdgeS005G017082P01AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G017082P01AtanValue_exact : atanI q11EdgeS005G017082P01AtanArgument = q11EdgeS005G017082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G017082P01AtanArgument q11EdgeS005G017082P01AtanMagnitude q11EdgeS005G017082P01AtanPositive q11EdgeS005G017082P01AtanValue
    q11EdgeS005G017082P01AtanMagnitude_exact q11EdgeS005G017082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P01AtanArgument = N3.frac (405081551385267821903) (2322771797837500000000) := by simp only [q11EdgeS005G017082P01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2322771797837500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2322771797837500000000 ≤ (405081551385267821903 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G017082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P01AtanPositive.lo = N3.frac (73506216727474265276642156056535063965095864305774262912476022574150490319361782714308382052345711890898142172724996442498089005392987323268790526772397250660821) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_31528aead1e2d88b
  have hBridge10 : q11EdgeS005G017082P01AtanPositive.hi = N3.frac (73506216727861563438716827920079075314273063903468800261613627691646516332922292650593426709015494747751183728284617111627188812377148913751588599629563969713707) (((68187713623046875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a30c2d84a23713e4
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (189840930718 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) ≤ (73506216727474265276642156056535063965095864305774262912476022574150490319361782714308382052345711890898142172724996442498089005392987323268790526772397250660821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 267235926603890456297727361029122916771434347343911469278619674544514134247584294706534444115694886694440704395507764480627646683851020200463008539786389378564096 rfl
  have hInt13 : (73506216727474265276642156056535063965095864305774262912476022574150490319361782714308382052345711890898142172724996442498089005392987323268790526772397250660821 : Int) * 1099511627776 < ((189840930718 : Int)+1) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 158493865700326776489946974317502203126455299568749963533937016841163354700500044127468787636776419034333605859887311388025708458874185029104991460213610621435903 rfl
  have hBridge14 : (rdn q11EdgeS005G017082P01AtanPositive.lo) = N3.frac (189840930718) 1099511627776 := root129_rdn_cert (189840930718 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((189840930720 : Int)-1) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) < (73506216727861563438716827920079075314273063903468800261613627691646516332922292650593426709015494747751183728284617111627188812377148913751588599629563969713707 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 267344966917048753456396296432938444799917798004766269018426282539993174816891452652375216614170898535596058671343529678697215343484233785194230953038348269125631 rfl
  have hInt17 : (73506216727861563438716827920079075314273063903468800261613627691646516332922292650593426709015494747751183728284617111627188812377148913751588599629563969713707 : Int) * 1099511627776 ≤ (189840930720 : Int) * ((68187713623046875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 158384825387168479331278038913686675097971848907895163794130408845684314131192886181628015138300407193178251584051546189956139799240971444373769046961651730874368 rfl
  have hBridge18 : (rup q11EdgeS005G017082P01AtanPositive.hi) = N3.frac (189840930720) 1099511627776 := root129_rup_cert (189840930720 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G017082P01AtanValue.lo = N3.frac (94920465359) (549755813888) := by simp only [q11EdgeS005G017082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G017082P01AtanValue.hi = N3.frac (5932529085) (34359738368) := by simp only [q11EdgeS005G017082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (189840930718 : Int) * 549755813888 = (94920465359 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G017082P01AtanPositive.lo) = q11EdgeS005G017082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (189840930720 : Int) * 34359738368 = (5932529085 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G017082P01AtanPositive.hi) = q11EdgeS005G017082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G017082P01 : EV := ⟨⟨((5395103909 : Rat) / 1099511627776), ((674387989 : Rat) / 137438953472)⟩, ⟨((41195796039 : Rat) / 1099511627776), ((5149474505 : Rat) / 137438953472)⟩, ⟨((94920465359 : Rat) / 549755813888), ((5932529085 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS005G017082P01AtU_exact : edge q11EdgeS005G017082P01U q11EdgeS005G017082Y = q11EdgeS005G017082P01 := by
  refine q11Edge082_exact q11EdgeS005G017082P01U q11EdgeS005G017082Y q11EdgeS005G017082P01LogArgument q11EdgeS005G017082P01AtanArgument q11EdgeS005G017082P01LogValue q11EdgeS005G017082P01AtanValue q11EdgeS005G017082P01
    q11EdgeS005G017082P01LogArgument_exact q11EdgeS005G017082P01AtanArgument_exact q11EdgeS005G017082P01LogValue_exact q11EdgeS005G017082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P01U = N3.frac (405081551385267821903) (2271122331711218922500) := by simp only [q11EdgeS005G017082P01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (2271122331711218922500 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 2271122331711218922500 ≤ (405081551385267821903 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G017082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 908448932684487569 ≤ (929108719135000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G017082P01LogValue.lo = N3.frac (41195796039) (549755813888) := by simp only [q11EdgeS005G017082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G017082P01LogValue.hi = N3.frac (5149474505) (68719476736) := by simp only [q11EdgeS005G017082P01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (41195796039 : Int) * (1099511627776 : Int) = (41195796039 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P01LogValue.lo) = N3.frac (41195796039) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (5149474505 : Int) * (137438953472 : Int) = (5149474505 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P01LogValue.hi) = N3.frac (5149474505) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G017082P01AtanValue.lo = N3.frac (94920465359) (549755813888) := by simp only [q11EdgeS005G017082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G017082P01AtanValue.hi = N3.frac (5932529085) (34359738368) := by simp only [q11EdgeS005G017082P01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((41195796039 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1058315831737 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P01LogValue.lo) - (1 : Rat)) = N3.frac (-1058315831737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2271122331711218922500 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2497125411818226941039067791360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (405081551385267821903 : Int) * (-1058315831737 : Int) * (2497125411818226941039067791360000 : Int) = (-428704218975614019465775831135511 : Int) * 2271122331711218922500 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P01LogValue.lo) - (1 : Rat))) = N3.frac (-428704218975614019465775831135511) (2497125411818226941039067791360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (929108719135000000 : Int) * (94920465359 : Int) * (7803516911931959190747086848 : Int) = (1377991124834353561632265625 : Int) * 908448932684487569 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G017082Y * q11EdgeS005G017082P01AtanValue.lo) = N3.frac (1377991124834353561632265625) (7803516911931959190747086848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2497125411818226941039067791360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (2497125411818226941039067791360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-428704218975614019465775831135511 : Int) * 7803516911931959190747086848 + (1377991124834353561632265625 : Int) * 2497125411818226941039067791360000) * (2497125411818226941039067791360000 : Int) = (12252940971379120256549168864489 : Int) * 2497125411818226941039067791360000 * 7803516911931959190747086848 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P01AtanValue.lo)) = N3.frac (12252940971379120256549168864489) (2497125411818226941039067791360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((5149474505 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-132289478967 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P01LogValue.hi) - (1 : Rat)) = N3.frac (-132289478967) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2271122331711218922500 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (312140676477278367629883473920000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (405081551385267821903 : Int) * (-132289478967 : Int) * (312140676477278367629883473920000 : Int) = (-53588027371901117239298820414201 : Int) * 2271122331711218922500 * 137438953472 := by decide +kernel
  have hBridge67 : (q11EdgeS005G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P01LogValue.hi) - (1 : Rat))) = N3.frac (-53588027371901117239298820414201) (312140676477278367629883473920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (487719806995747449421692928 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (929108719135000000 : Int) * (5932529085 : Int) * (487719806995747449421692928 : Int) = (86124445303054430335546875 : Int) * 908448932684487569 * 34359738368 := by decide +kernel
  have hBridge72 : (q11EdgeS005G017082Y * q11EdgeS005G017082P01AtanValue.hi) = N3.frac (86124445303054430335546875) (487719806995747449421692928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (312140676477278367629883473920000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (487719806995747449421692928 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (312140676477278367629883473920000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-53588027371901117239298820414201 : Int) * 487719806995747449421692928 + (86124445303054430335546875 : Int) * 312140676477278367629883473920000) * (312140676477278367629883473920000 : Int) = (1531617622053718175451179585799 : Int) * 312140676477278367629883473920000 * 487719806995747449421692928 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P01AtanValue.hi)) = N3.frac (1531617622053718175451179585799) (312140676477278367629883473920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2497125411818226941039067791360000 : Nat) := by decide +kernel
  have hInt79 : (5395103909 : Int) * 2497125411818226941039067791360000 ≤ (12252940971379120256549168864489 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (12252940971379120256549168864489 : Int) * 1099511627776 < ((5395103909 : Int)+1) * 2497125411818226941039067791360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P01AtanValue.lo))) = N3.frac (5395103909) 1099511627776 := root129_rdn_cert (5395103909 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (312140676477278367629883473920000 : Nat) := by decide +kernel
  have hInt83 : ((5395103912 : Int)-1) * 312140676477278367629883473920000 < (1531617622053718175451179585799 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1531617622053718175451179585799 : Int) * 1099511627776 ≤ (5395103912 : Int) * 312140676477278367629883473920000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P01AtanValue.hi))) = N3.frac (5395103912) 1099511627776 := root129_rup_cert (5395103912 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G017082P01.g.lo = N3.frac (5395103909) (1099511627776) := by simp only [q11EdgeS005G017082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5395103909 : Int) * 1099511627776 = (5395103909 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P01AtanValue.lo))) = q11EdgeS005G017082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G017082P01.g.hi = N3.frac (674387989) (137438953472) := by simp only [q11EdgeS005G017082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5395103912 : Int) * 137438953472 = (674387989 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G017082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P01AtanValue.hi))) = q11EdgeS005G017082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G017082P01.l.lo = N3.frac (41195796039) (1099511627776) := by simp only [q11EdgeS005G017082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (41195796039 : Int) * 1099511627776 = (41195796039 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P01LogValue.lo) = q11EdgeS005G017082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G017082P01.l.hi = N3.frac (5149474505) (137438953472) := by simp only [q11EdgeS005G017082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (5149474505 : Int) * 137438953472 = (5149474505 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P01LogValue.hi) = q11EdgeS005G017082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G017082P01.a.lo = N3.frac (94920465359) (549755813888) := by simp only [q11EdgeS005G017082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (94920465359 : Int) * 549755813888 = (94920465359 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G017082P01AtanValue.lo = q11EdgeS005G017082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G017082P01.a.hi = N3.frac (5932529085) (34359738368) := by simp only [q11EdgeS005G017082P01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (5932529085 : Int) * 34359738368 = (5932529085 : Int) * 34359738368 := by decide +kernel
  have hBridge115 : q11EdgeS005G017082P01AtanValue.hi = q11EdgeS005G017082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G017082P01_exact : edge (q11EdgeS005G017082X - pinnedEdge 1) q11EdgeS005G017082Y = q11EdgeS005G017082P01 := by
  rw [q11EdgeS005G017082P01U_exact]
  exact q11EdgeS005G017082P01AtU_exact

end Li2Lean.P0.Q11Data
end
