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

def q11EdgeS005G017082P03U : Rat := ((-81349515771268454361 : Rat) / 1135561165855609461250)
def q11EdgeS005G017082P03LogArgument : Rat := ((1355434949923532847408090561022405939918321 : Rat) / 1289499161399350978936212262680515251562500)
def q11EdgeS005G017082P03AtanArgument : Rat := ((-81349515771268454361 : Rat) / 1161385898918750000000)
theorem q11EdgeS005G017082P03U_exact : q11EdgeS005G017082X - pinnedEdge 3 = q11EdgeS005G017082P03U := by
  have hBridge1 : q11EdgeS005G017082X = N3.frac (2513504851553949835681) (4542244663422437845000) := by simp only [q11EdgeS005G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1135561165855609461250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((2513504851553949835681 : Int) * 32 - (20 : Int) * 4542244663422437845000) * (1135561165855609461250 : Int) = (-81349515771268454361 : Int) * 4542244663422437845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082X - pinnedEdge 3) = N3.frac (-81349515771268454361) (1135561165855609461250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G017082P03U = N3.frac (-81349515771268454361) (1135561165855609461250) := by simp only [q11EdgeS005G017082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1135561165855609461250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1135561165855609461250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-81349515771268454361 : Int) * 1135561165855609461250 = (-81349515771268454361 : Int) * 1135561165855609461250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G017082X - pinnedEdge 3) = q11EdgeS005G017082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G017082P03LogArgument_exact : q11EdgeS005G017082P03U ^ 2 + q11EdgeS005G017082Y ^ 2 = q11EdgeS005G017082P03LogArgument := by
  have hBridge1 : q11EdgeS005G017082P03U = N3.frac (-81349515771268454361) (1135561165855609461250) := by simp only [q11EdgeS005G017082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1135561165855609461250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1135561165855609461250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1289499161399350978936212262680515251562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-81349515771268454361 : Int) * (-81349515771268454361 : Int) * (1289499161399350978936212262680515251562500 : Int) = (6617743716219854988988998522405939918321 : Int) * 1135561165855609461250 * 1135561165855609461250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P03U * q11EdgeS005G017082P03U) = N3.frac (6617743716219854988988998522405939918321) (1289499161399350978936212262680515251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P03U ^ 2) = (q11EdgeS005G017082P03U * q11EdgeS005G017082P03U) := pow_two q11EdgeS005G017082P03U
  have hBridge8 : (q11EdgeS005G017082P03U ^ 2) = N3.frac (6617743716219854988988998522405939918321) (1289499161399350978936212262680515251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (825279463295584626519175848115529761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (929108719135000000 : Int) * (929108719135000000 : Int) * (825279463295584626519175848115529761 : Int) = (863243011972680315148225000000000000 : Int) * 908448932684487569 * 908448932684487569 := by decide +kernel
  have hBridge14 : (q11EdgeS005G017082Y * q11EdgeS005G017082Y) = N3.frac (863243011972680315148225000000000000) (825279463295584626519175848115529761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G017082Y ^ 2) = (q11EdgeS005G017082Y * q11EdgeS005G017082Y) := pow_two q11EdgeS005G017082Y
  have hBridge16 : (q11EdgeS005G017082Y ^ 2) = N3.frac (863243011972680315148225000000000000) (825279463295584626519175848115529761) := hBridge15.trans hBridge14
  have hInt17 : (1289499161399350978936212262680515251562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (825279463295584626519175848115529761 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1289499161399350978936212262680515251562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((6617743716219854988988998522405939918321 : Int) * 825279463295584626519175848115529761 + (863243011972680315148225000000000000 : Int) * 1289499161399350978936212262680515251562500) * (1289499161399350978936212262680515251562500 : Int) = (1355434949923532847408090561022405939918321 : Int) * 1289499161399350978936212262680515251562500 * 825279463295584626519175848115529761 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G017082P03U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = N3.frac (1355434949923532847408090561022405939918321) (1289499161399350978936212262680515251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082P03LogArgument = N3.frac (1355434949923532847408090561022405939918321) (1289499161399350978936212262680515251562500) := by simp only [q11EdgeS005G017082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1289499161399350978936212262680515251562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1289499161399350978936212262680515251562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1355434949923532847408090561022405939918321 : Int) * 1289499161399350978936212262680515251562500 = (1355434949923532847408090561022405939918321 : Int) * 1289499161399350978936212262680515251562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G017082P03U ^ 2) + (q11EdgeS005G017082Y ^ 2)) = q11EdgeS005G017082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G017082P03AtanArgument_exact : q11EdgeS005G017082P03U / q11EdgeS005G017082Y = q11EdgeS005G017082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G017082P03U = N3.frac (-81349515771268454361) (1135561165855609461250) := by simp only [q11EdgeS005G017082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082Y = N3.frac (929108719135000000) (908448932684487569) := by simp only [q11EdgeS005G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1135561165855609461250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (929108719135000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-81349515771268454361 : Int) * 908448932684487569 * (1161385898918750000000 : Int) = (-81349515771268454361 : Int) * 1135561165855609461250 * (929108719135000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P03U / q11EdgeS005G017082Y) = N3.frac (-81349515771268454361) (1161385898918750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G017082P03AtanArgument = N3.frac (-81349515771268454361) (1161385898918750000000) := by simp only [q11EdgeS005G017082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-81349515771268454361 : Int) * 1161385898918750000000 = (-81349515771268454361 : Int) * 1161385898918750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P03U / q11EdgeS005G017082Y) = q11EdgeS005G017082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G017082P03LogK : Int := 0
def q11EdgeS005G017082P03LogDown : Rat := ((1155732809099 : Rat) / 1099511627776)
def q11EdgeS005G017082P03LogUp : Rat := ((288933202275 : Rat) / 274877906944)
def q11EdgeS005G017082P03LogY : Rat := ((56221181323 : Rat) / 2255244436875)
theorem q11EdgeS005G017082P03LogK_exact : logRed q11EdgeS005G017082P03LogArgument = q11EdgeS005G017082P03LogK := by
  have hBridge1 : q11EdgeS005G017082P03LogArgument = N3.frac (1355434949923532847408090561022405939918321) (1289499161399350978936212262680515251562500) := by simp only [q11EdgeS005G017082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1289499161399350978936212262680515251562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (506628136851933627070943526089239024083581 : Int) * 1355434949923532847408090561022405939918321 + (-532533485759348728502121166794519594313771 : Int) * 1289499161399350978936212262680515251562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G017082P03LogArgument.num = (1355434949923532847408090561022405939918321 : Int) ∧ q11EdgeS005G017082P03LogArgument.den = (1289499161399350978936212262680515251562500 : Nat) := N3.canonical hInt2 (506628136851933627070943526089239024083581) (-532533485759348728502121166794519594313771) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1355434949923532847408090561022405939918321 := by decide +kernel
  have hInt6 : (1355434949923532847408090561022405939918321 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1355434949923532847408090561022405939918321 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 139 ≤ 1289499161399350978936212262680515251562500 := by decide +kernel
  have hInt9 : (1289499161399350978936212262680515251562500 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1289499161399350978936212262680515251562500 = 139 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1289499161399350978936212262680515251562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1289499161399350978936212262680515251562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1355434949923532847408090561022405939918321 : Int) * 1 * (1289499161399350978936212262680515251562500 : Int) = (1355434949923532847408090561022405939918321 : Int) * 1289499161399350978936212262680515251562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P03LogArgument / pow2z (0 : Int)) = N3.frac (1355434949923532847408090561022405939918321) (1289499161399350978936212262680515251562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1289499161399350978936212262680515251562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1355434949923532847408090561022405939918321 : Int) * 3 ≤ (4 : Int) * 1289499161399350978936212262680515251562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G017082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1289499161399350978936212262680515251562500 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1289499161399350978936212262680515251562500 ≤ (1355434949923532847408090561022405939918321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G017082P03LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 139 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G017082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G017082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1355434949923532847408090561022405939918321 : Int) - (Nat.log2 1289499161399350978936212262680515251562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G017082P03LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G017082P03LogDown_exact : rdn (q11EdgeS005G017082P03LogArgument / pow2z q11EdgeS005G017082P03LogK) = q11EdgeS005G017082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G017082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P03LogArgument = N3.frac (1355434949923532847408090561022405939918321) (1289499161399350978936212262680515251562500) := by simp only [q11EdgeS005G017082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1289499161399350978936212262680515251562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1289499161399350978936212262680515251562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1355434949923532847408090561022405939918321 : Int) * 1 * (1289499161399350978936212262680515251562500 : Int) = (1355434949923532847408090561022405939918321 : Int) * 1289499161399350978936212262680515251562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P03LogArgument / pow2z q11EdgeS005G017082P03LogK) = N3.frac (1355434949923532847408090561022405939918321) (1289499161399350978936212262680515251562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1289499161399350978936212262680515251562500 : Nat) := by decide +kernel
  have hInt17 : (1155732809099 : Int) * 1289499161399350978936212262680515251562500 ≤ (1355434949923532847408090561022405939918321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1355434949923532847408090561022405939918321 : Int) * 1099511627776 < ((1155732809099 : Int)+1) * 1289499161399350978936212262680515251562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G017082P03LogArgument / pow2z q11EdgeS005G017082P03LogK)) = N3.frac (1155732809099) 1099511627776 := root129_rdn_cert (1155732809099 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P03LogDown = N3.frac (1155732809099) (1099511627776) := by simp only [q11EdgeS005G017082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1155732809099 : Int) * 1099511627776 = (1155732809099 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G017082P03LogArgument / pow2z q11EdgeS005G017082P03LogK)) = q11EdgeS005G017082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P03LogUp_exact : rup (q11EdgeS005G017082P03LogArgument / pow2z q11EdgeS005G017082P03LogK) = q11EdgeS005G017082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G017082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G017082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G017082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P03LogArgument = N3.frac (1355434949923532847408090561022405939918321) (1289499161399350978936212262680515251562500) := by simp only [q11EdgeS005G017082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1289499161399350978936212262680515251562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1289499161399350978936212262680515251562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1355434949923532847408090561022405939918321 : Int) * 1 * (1289499161399350978936212262680515251562500 : Int) = (1355434949923532847408090561022405939918321 : Int) * 1289499161399350978936212262680515251562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P03LogArgument / pow2z q11EdgeS005G017082P03LogK) = N3.frac (1355434949923532847408090561022405939918321) (1289499161399350978936212262680515251562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1289499161399350978936212262680515251562500 : Nat) := by decide +kernel
  have hInt17 : ((1155732809100 : Int)-1) * 1289499161399350978936212262680515251562500 < (1355434949923532847408090561022405939918321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1355434949923532847408090561022405939918321 : Int) * 1099511627776 ≤ (1155732809100 : Int) * 1289499161399350978936212262680515251562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G017082P03LogArgument / pow2z q11EdgeS005G017082P03LogK)) = N3.frac (1155732809100) 1099511627776 := root129_rup_cert (1155732809100 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G017082P03LogUp = N3.frac (288933202275) (274877906944) := by simp only [q11EdgeS005G017082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1155732809100 : Int) * 274877906944 = (288933202275 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G017082P03LogArgument / pow2z q11EdgeS005G017082P03LogK)) = q11EdgeS005G017082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G017082P03LogY_exact : logCoordinate q11EdgeS005G017082P03LogDown = q11EdgeS005G017082P03LogY := by
  have hBridge1 : q11EdgeS005G017082P03LogDown = N3.frac (1155732809099) (1099511627776) := by simp only [q11EdgeS005G017082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1155732809099 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (56221181323 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G017082P03LogDown - (1 : Rat)) = N3.frac (56221181323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1155732809099 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2255244436875 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G017082P03LogDown + (1 : Rat)) = N3.frac (2255244436875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (56221181323 : Int) * 1099511627776 * (2255244436875 : Int) = (56221181323 : Int) * 1099511627776 * (2255244436875 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G017082P03LogDown - (1 : Rat)) / (q11EdgeS005G017082P03LogDown + (1 : Rat))) = N3.frac (56221181323) (2255244436875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G017082P03LogDown = ((q11EdgeS005G017082P03LogDown - (1 : Rat)) / (q11EdgeS005G017082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G017082P03LogDown = N3.frac (56221181323) (2255244436875) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G017082P03LogY = N3.frac (56221181323) (2255244436875) := by simp only [q11EdgeS005G017082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (56221181323 : Int) * 2255244436875 = (56221181323 : Int) * 2255244436875 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G017082P03LogDown = q11EdgeS005G017082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G017082P03LogH0 : Rat := ((87376704757987584875637688984168407566995767230599613002946762983053323893226965227706253730621957989593490748357199142785556 : Rat) / 87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375)
def q11EdgeS005G017082P03LogH1 : Rat := ((5727421649862010831718644432842165564480287907189356592431853314209104203530194452390478007190561189 : Rat) / 17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375)
def q11EdgeS005G017082P03LogH2 : Rat := ((675700158533089995987690126225618916978251274157438648139169382466404333216 : Rat) / 3377001018651395124982375343104347941072528247084549483892858028411865234375)
def q11EdgeS005G017082P03LogH3 : Rat := ((94897743670339975014876181992204276294106707229229 : Rat) / 663963111135799938266524785098120247460784912109375)
def q11EdgeS005G017082P03LogH4 : Rat := ((2073179613395413972359068 : Rat) / 18649134056870664819140625)
def q11EdgeS005G017082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P03LogP1 : Rat := ((3160821229353644030329 : Rat) / 5086127470055635859765625)
def q11EdgeS005G017082P03LogP2 : Rat := ((9990790843932681558271110208869338671848241 : Rat) / 25868692641654543049345121497329360290679931640625)
def q11EdgeS005G017082P03LogP3 : Rat := ((31579103797534429256502550428220357240678474749173460918689301289 : Rat) / 131571468259145264609702935445623945756072529107190239632189273834228515625)
def q11EdgeS005G017082P03LogP4 : Rat := ((99815901687209103393489852461570238720403797304045638751929146450259119648974934794081 : Rat) / 669189258988391900809052115297875857564893055568119185401834624043667101096385158598423004150390625)
def q11EdgeS005G017082P03LogP5 : Rat := ((315500221080006749531786524488461339427123398779842673196881395109016426711845520785072900019627778533682649 : Rat) / 3403581872807035377600175869121275590277904767523168121944082359309170303229482779560715794459620155976153910160064697265625)
def q11EdgeS005G017082P03LogP6 : Rat := ((997239796655453411135780768966200787422777260396869009444136254169602250340672825335462271790713119612391839315212182871017061521 : Rat) / 17311051259867269847050392690612906145157684764580369150715974690125482667554052471759257397040588700056802505737611141967136063612997531890869140625)
theorem q11EdgeS005G017082P03LogH6_exact : hsum (q11EdgeS005G017082P03LogY ^ 2) 6 0 = q11EdgeS005G017082P03LogH6 := by
  have hBridge1 : q11EdgeS005G017082P03LogY = N3.frac (56221181323) (2255244436875) := by simp only [q11EdgeS005G017082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56221181323 : Int) * (56221181323 : Int) * (5086127470055635859765625 : Int) = (3160821229353644030329 : Int) * 2255244436875 * 2255244436875 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) = N3.frac (3160821229353644030329) (5086127470055635859765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P03LogY ^ 2) = (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) := pow_two q11EdgeS005G017082P03LogY
  have hBridge8 : (q11EdgeS005G017082P03LogY ^ 2) = N3.frac (3160821229353644030329) (5086127470055635859765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G017082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G017082P03LogH5_exact : hsum (q11EdgeS005G017082P03LogY ^ 2) 5 1 = q11EdgeS005G017082P03LogH5 := by
  have hBridge1 : q11EdgeS005G017082P03LogY = N3.frac (56221181323) (2255244436875) := by simp only [q11EdgeS005G017082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56221181323 : Int) * (56221181323 : Int) * (5086127470055635859765625 : Int) = (3160821229353644030329 : Int) * 2255244436875 * 2255244436875 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) = N3.frac (3160821229353644030329) (5086127470055635859765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P03LogY ^ 2) = (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) := pow_two q11EdgeS005G017082P03LogY
  have hBridge8 : (q11EdgeS005G017082P03LogY ^ 2) = N3.frac (3160821229353644030329) (5086127470055635859765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3160821229353644030329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5086127470055635859765625 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH6)) = q11EdgeS005G017082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P03LogY ^ 2) 5 0 q11EdgeS005G017082P03LogH6 q11EdgeS005G017082P03LogH5 q11EdgeS005G017082P03LogH6_exact hBridge32
theorem q11EdgeS005G017082P03LogH4_exact : hsum (q11EdgeS005G017082P03LogY ^ 2) 4 2 = q11EdgeS005G017082P03LogH4 := by
  have hBridge1 : q11EdgeS005G017082P03LogY = N3.frac (56221181323) (2255244436875) := by simp only [q11EdgeS005G017082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56221181323 : Int) * (56221181323 : Int) * (5086127470055635859765625 : Int) = (3160821229353644030329 : Int) * 2255244436875 * 2255244436875 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) = N3.frac (3160821229353644030329) (5086127470055635859765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P03LogY ^ 2) = (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) := pow_two q11EdgeS005G017082P03LogY
  have hBridge8 : (q11EdgeS005G017082P03LogY ^ 2) = N3.frac (3160821229353644030329) (5086127470055635859765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P03LogH4 = N3.frac (2073179613395413972359068) (18649134056870664819140625) := by simp only [q11EdgeS005G017082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (55947402170611994457421875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3160821229353644030329 : Int) * (1 : Int) * (55947402170611994457421875 : Int) = (3160821229353644030329 : Int) * 5086127470055635859765625 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH5) = N3.frac (3160821229353644030329) (55947402170611994457421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (55947402170611994457421875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18649134056870664819140625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 55947402170611994457421875 + (3160821229353644030329 : Int) * 9) * (18649134056870664819140625 : Int) = (2073179613395413972359068 : Int) * 9 * 55947402170611994457421875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH5)) = N3.frac (2073179613395413972359068) (18649134056870664819140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18649134056870664819140625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18649134056870664819140625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2073179613395413972359068 : Int) * 18649134056870664819140625 = (2073179613395413972359068 : Int) * 18649134056870664819140625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH5)) = q11EdgeS005G017082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P03LogY ^ 2) 4 1 q11EdgeS005G017082P03LogH5 q11EdgeS005G017082P03LogH4 q11EdgeS005G017082P03LogH5_exact hBridge32
theorem q11EdgeS005G017082P03LogH3_exact : hsum (q11EdgeS005G017082P03LogY ^ 2) 3 3 = q11EdgeS005G017082P03LogH3 := by
  have hBridge1 : q11EdgeS005G017082P03LogY = N3.frac (56221181323) (2255244436875) := by simp only [q11EdgeS005G017082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56221181323 : Int) * (56221181323 : Int) * (5086127470055635859765625 : Int) = (3160821229353644030329 : Int) * 2255244436875 * 2255244436875 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) = N3.frac (3160821229353644030329) (5086127470055635859765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P03LogY ^ 2) = (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) := pow_two q11EdgeS005G017082P03LogY
  have hBridge8 : (q11EdgeS005G017082P03LogY ^ 2) = N3.frac (3160821229353644030329) (5086127470055635859765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P03LogH3 = N3.frac (94897743670339975014876181992204276294106707229229) (663963111135799938266524785098120247460784912109375) := by simp only [q11EdgeS005G017082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P03LogH4 = N3.frac (2073179613395413972359068) (18649134056870664819140625) := by simp only [q11EdgeS005G017082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18649134056870664819140625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (94851873019399991180932112156874321065826416015625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3160821229353644030329 : Int) * (2073179613395413972359068 : Int) * (94851873019399991180932112156874321065826416015625 : Int) = (6552950134283404849152833618565032611470173372 : Int) * 5086127470055635859765625 * 18649134056870664819140625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH4) = N3.frac (6552950134283404849152833618565032611470173372) (94851873019399991180932112156874321065826416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (94851873019399991180932112156874321065826416015625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (663963111135799938266524785098120247460784912109375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 94851873019399991180932112156874321065826416015625 + (6552950134283404849152833618565032611470173372 : Int) * 7) * (663963111135799938266524785098120247460784912109375 : Int) = (94897743670339975014876181992204276294106707229229 : Int) * 7 * 94851873019399991180932112156874321065826416015625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH4)) = N3.frac (94897743670339975014876181992204276294106707229229) (663963111135799938266524785098120247460784912109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (663963111135799938266524785098120247460784912109375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (663963111135799938266524785098120247460784912109375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (94897743670339975014876181992204276294106707229229 : Int) * 663963111135799938266524785098120247460784912109375 = (94897743670339975014876181992204276294106707229229 : Int) * 663963111135799938266524785098120247460784912109375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH4)) = q11EdgeS005G017082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P03LogY ^ 2) 3 2 q11EdgeS005G017082P03LogH4 q11EdgeS005G017082P03LogH3 q11EdgeS005G017082P03LogH4_exact hBridge32
theorem q11EdgeS005G017082P03LogH2_exact : hsum (q11EdgeS005G017082P03LogY ^ 2) 2 4 = q11EdgeS005G017082P03LogH2 := by
  have hBridge1 : q11EdgeS005G017082P03LogY = N3.frac (56221181323) (2255244436875) := by simp only [q11EdgeS005G017082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56221181323 : Int) * (56221181323 : Int) * (5086127470055635859765625 : Int) = (3160821229353644030329 : Int) * 2255244436875 * 2255244436875 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) = N3.frac (3160821229353644030329) (5086127470055635859765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P03LogY ^ 2) = (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) := pow_two q11EdgeS005G017082P03LogY
  have hBridge8 : (q11EdgeS005G017082P03LogY ^ 2) = N3.frac (3160821229353644030329) (5086127470055635859765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P03LogH2 = N3.frac (675700158533089995987690126225618916978251274157438648139169382466404333216) (3377001018651395124982375343104347941072528247084549483892858028411865234375) := by simp only [q11EdgeS005G017082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P03LogH3 = N3.frac (94897743670339975014876181992204276294106707229229) (663963111135799938266524785098120247460784912109375) := by simp only [q11EdgeS005G017082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (663963111135799938266524785098120247460784912109375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3377001018651395124982375343104347941072528247084549483892858028411865234375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3160821229353644030329 : Int) * (94897743670339975014876181992204276294106707229229 : Int) * (3377001018651395124982375343104347941072528247084549483892858028411865234375 : Int) = (299954802810970991215057604749328763745624740528751360597776784031286341 : Int) * 5086127470055635859765625 * 663963111135799938266524785098120247460784912109375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH3) = N3.frac (299954802810970991215057604749328763745624740528751360597776784031286341) (3377001018651395124982375343104347941072528247084549483892858028411865234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3377001018651395124982375343104347941072528247084549483892858028411865234375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3377001018651395124982375343104347941072528247084549483892858028411865234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3377001018651395124982375343104347941072528247084549483892858028411865234375 + (299954802810970991215057604749328763745624740528751360597776784031286341 : Int) * 5) * (3377001018651395124982375343104347941072528247084549483892858028411865234375 : Int) = (675700158533089995987690126225618916978251274157438648139169382466404333216 : Int) * 5 * 3377001018651395124982375343104347941072528247084549483892858028411865234375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH3)) = N3.frac (675700158533089995987690126225618916978251274157438648139169382466404333216) (3377001018651395124982375343104347941072528247084549483892858028411865234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3377001018651395124982375343104347941072528247084549483892858028411865234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3377001018651395124982375343104347941072528247084549483892858028411865234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (675700158533089995987690126225618916978251274157438648139169382466404333216 : Int) * 3377001018651395124982375343104347941072528247084549483892858028411865234375 = (675700158533089995987690126225618916978251274157438648139169382466404333216 : Int) * 3377001018651395124982375343104347941072528247084549483892858028411865234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH3)) = q11EdgeS005G017082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P03LogY ^ 2) 2 3 q11EdgeS005G017082P03LogH3 q11EdgeS005G017082P03LogH2 q11EdgeS005G017082P03LogH3_exact hBridge32
theorem q11EdgeS005G017082P03LogH1_exact : hsum (q11EdgeS005G017082P03LogY ^ 2) 1 5 = q11EdgeS005G017082P03LogH1 := by
  have hBridge1 : q11EdgeS005G017082P03LogY = N3.frac (56221181323) (2255244436875) := by simp only [q11EdgeS005G017082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56221181323 : Int) * (56221181323 : Int) * (5086127470055635859765625 : Int) = (3160821229353644030329 : Int) * 2255244436875 * 2255244436875 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) = N3.frac (3160821229353644030329) (5086127470055635859765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P03LogY ^ 2) = (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) := pow_two q11EdgeS005G017082P03LogY
  have hBridge8 : (q11EdgeS005G017082P03LogY ^ 2) = N3.frac (3160821229353644030329) (5086127470055635859765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P03LogH1 = N3.frac (5727421649862010831718644432842165564480287907189356592431853314209104203530194452390478007190561189) (17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375) := by simp only [q11EdgeS005G017082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P03LogH2 = N3.frac (675700158533089995987690126225618916978251274157438648139169382466404333216) (3377001018651395124982375343104347941072528247084549483892858028411865234375) := by simp only [q11EdgeS005G017082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3377001018651395124982375343104347941072528247084549483892858028411865234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3160821229353644030329 : Int) * (675700158533089995987690126225618916978251274157438648139169382466404333216 : Int) * (17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375 : Int) = (2135767405769013685643001960338783091758431773225783993934864057730116372232539937303416126108064 : Int) * 5086127470055635859765625 * 3377001018651395124982375343104347941072528247084549483892858028411865234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH2) = N3.frac (2135767405769013685643001960338783091758431773225783993934864057730116372232539937303416126108064) (17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375 + (2135767405769013685643001960338783091758431773225783993934864057730116372232539937303416126108064 : Int) * 3) * (17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375 : Int) = (5727421649862010831718644432842165564480287907189356592431853314209104203530194452390478007190561189 : Int) * 3 * 17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH2)) = N3.frac (5727421649862010831718644432842165564480287907189356592431853314209104203530194452390478007190561189) (17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5727421649862010831718644432842165564480287907189356592431853314209104203530194452390478007190561189 : Int) * 17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375 = (5727421649862010831718644432842165564480287907189356592431853314209104203530194452390478007190561189 : Int) * 17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH2)) = q11EdgeS005G017082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P03LogY ^ 2) 1 4 q11EdgeS005G017082P03LogH2 q11EdgeS005G017082P03LogH1 q11EdgeS005G017082P03LogH2_exact hBridge32
theorem q11EdgeS005G017082P03LogH0_exact : hsum (q11EdgeS005G017082P03LogY ^ 2) 0 6 = q11EdgeS005G017082P03LogH0 := by
  have hBridge1 : q11EdgeS005G017082P03LogY = N3.frac (56221181323) (2255244436875) := by simp only [q11EdgeS005G017082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56221181323 : Int) * (56221181323 : Int) * (5086127470055635859765625 : Int) = (3160821229353644030329 : Int) * 2255244436875 * 2255244436875 := by decide +kernel
  have hBridge6 : (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) = N3.frac (3160821229353644030329) (5086127470055635859765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P03LogY ^ 2) = (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) := pow_two q11EdgeS005G017082P03LogY
  have hBridge8 : (q11EdgeS005G017082P03LogY ^ 2) = N3.frac (3160821229353644030329) (5086127470055635859765625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G017082P03LogH0 = N3.frac (87376704757987584875637688984168407566995767230599613002946762983053323893226965227706253730621957989593490748357199142785556) (87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375) := by simp only [q11EdgeS005G017082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G017082P03LogH1 = N3.frac (5727421649862010831718644432842165564480287907189356592431853314209104203530194452390478007190561189) (17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375) := by simp only [q11EdgeS005G017082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3160821229353644030329 : Int) * (5727421649862010831718644432842165564480287907189356592431853314209104203530194452390478007190561189 : Int) * (87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375 : Int) = (18103355940343517233175010055667416529544864171631206381982427451286110336907218981215006158373986205540387582205246301181 : Int) * 5086127470055635859765625 * 17175857647368725454099004292645480344165588426248392425313755350454122261473885737359523773193359375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH1) = N3.frac (18103355940343517233175010055667416529544864171631206381982427451286110336907218981215006158373986205540387582205246301181) (87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375 + (18103355940343517233175010055667416529544864171631206381982427451286110336907218981215006158373986205540387582205246301181 : Int) * 1) * (87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375 : Int) = (87376704757987584875637688984168407566995767230599613002946762983053323893226965227706253730621957989593490748357199142785556 : Int) * 1 * 87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH1)) = N3.frac (87376704757987584875637688984168407566995767230599613002946762983053323893226965227706253730621957989593490748357199142785556) (87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (87376704757987584875637688984168407566995767230599613002946762983053323893226965227706253730621957989593490748357199142785556 : Int) * 87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375 = (87376704757987584875637688984168407566995767230599613002946762983053323893226965227706253730621957989593490748357199142785556 : Int) * 87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G017082P03LogY ^ 2) * q11EdgeS005G017082P03LogH1)) = q11EdgeS005G017082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G017082P03LogY ^ 2) 0 5 q11EdgeS005G017082P03LogH1 q11EdgeS005G017082P03LogH0 q11EdgeS005G017082P03LogH1_exact hBridge32
theorem q11EdgeS005G017082P03LogP0_exact : (q11EdgeS005G017082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P03LogP0 := by
  have hBridge1 : q11EdgeS005G017082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G017082P03LogP1_exact : (q11EdgeS005G017082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P03LogP1 := by
  have hBridge1 : q11EdgeS005G017082P03LogP1 = N3.frac (3160821229353644030329) (5086127470055635859765625) := by simp only [q11EdgeS005G017082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P03LogY = N3.frac (56221181323) (2255244436875) := by simp only [q11EdgeS005G017082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56221181323 : Int) * (56221181323 : Int) * (5086127470055635859765625 : Int) = (3160821229353644030329 : Int) * 2255244436875 * 2255244436875 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) = N3.frac (3160821229353644030329) (5086127470055635859765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P03LogY ^ 2) = (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) := pow_two q11EdgeS005G017082P03LogY
  have hBridge10 : (q11EdgeS005G017082P03LogY ^ 2) = N3.frac (3160821229353644030329) (5086127470055635859765625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3160821229353644030329 : Int) * (5086127470055635859765625 : Int) = (3160821229353644030329 : Int) * 1 * 5086127470055635859765625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P03LogP0 * (q11EdgeS005G017082P03LogY ^ 2)) = N3.frac (3160821229353644030329) (5086127470055635859765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3160821229353644030329 : Int) * 5086127470055635859765625 = (3160821229353644030329 : Int) * 5086127470055635859765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P03LogP0 * (q11EdgeS005G017082P03LogY ^ 2)) = q11EdgeS005G017082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P03LogY ^ 2) 0 q11EdgeS005G017082P03LogP0 q11EdgeS005G017082P03LogP1 q11EdgeS005G017082P03LogP0_exact hBridge19
theorem q11EdgeS005G017082P03LogP2_exact : (q11EdgeS005G017082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P03LogP2 := by
  have hBridge1 : q11EdgeS005G017082P03LogP2 = N3.frac (9990790843932681558271110208869338671848241) (25868692641654543049345121497329360290679931640625) := by simp only [q11EdgeS005G017082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P03LogP1 = N3.frac (3160821229353644030329) (5086127470055635859765625) := by simp only [q11EdgeS005G017082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P03LogY = N3.frac (56221181323) (2255244436875) := by simp only [q11EdgeS005G017082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56221181323 : Int) * (56221181323 : Int) * (5086127470055635859765625 : Int) = (3160821229353644030329 : Int) * 2255244436875 * 2255244436875 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) = N3.frac (3160821229353644030329) (5086127470055635859765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P03LogY ^ 2) = (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) := pow_two q11EdgeS005G017082P03LogY
  have hBridge10 : (q11EdgeS005G017082P03LogY ^ 2) = N3.frac (3160821229353644030329) (5086127470055635859765625) := hBridge9.trans hBridge8
  have hInt11 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25868692641654543049345121497329360290679931640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3160821229353644030329 : Int) * (3160821229353644030329 : Int) * (25868692641654543049345121497329360290679931640625 : Int) = (9990790843932681558271110208869338671848241 : Int) * 5086127470055635859765625 * 5086127470055635859765625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P03LogP1 * (q11EdgeS005G017082P03LogY ^ 2)) = N3.frac (9990790843932681558271110208869338671848241) (25868692641654543049345121497329360290679931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25868692641654543049345121497329360290679931640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25868692641654543049345121497329360290679931640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9990790843932681558271110208869338671848241 : Int) * 25868692641654543049345121497329360290679931640625 = (9990790843932681558271110208869338671848241 : Int) * 25868692641654543049345121497329360290679931640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P03LogP1 * (q11EdgeS005G017082P03LogY ^ 2)) = q11EdgeS005G017082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P03LogY ^ 2) 1 q11EdgeS005G017082P03LogP1 q11EdgeS005G017082P03LogP2 q11EdgeS005G017082P03LogP1_exact hBridge19
theorem q11EdgeS005G017082P03LogP3_exact : (q11EdgeS005G017082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P03LogP3 := by
  have hBridge1 : q11EdgeS005G017082P03LogP3 = N3.frac (31579103797534429256502550428220357240678474749173460918689301289) (131571468259145264609702935445623945756072529107190239632189273834228515625) := by simp only [q11EdgeS005G017082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P03LogP2 = N3.frac (9990790843932681558271110208869338671848241) (25868692641654543049345121497329360290679931640625) := by simp only [q11EdgeS005G017082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P03LogY = N3.frac (56221181323) (2255244436875) := by simp only [q11EdgeS005G017082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56221181323 : Int) * (56221181323 : Int) * (5086127470055635859765625 : Int) = (3160821229353644030329 : Int) * 2255244436875 * 2255244436875 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) = N3.frac (3160821229353644030329) (5086127470055635859765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P03LogY ^ 2) = (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) := pow_two q11EdgeS005G017082P03LogY
  have hBridge10 : (q11EdgeS005G017082P03LogY ^ 2) = N3.frac (3160821229353644030329) (5086127470055635859765625) := hBridge9.trans hBridge8
  have hInt11 : (25868692641654543049345121497329360290679931640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (131571468259145264609702935445623945756072529107190239632189273834228515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9990790843932681558271110208869338671848241 : Int) * (3160821229353644030329 : Int) * (131571468259145264609702935445623945756072529107190239632189273834228515625 : Int) = (31579103797534429256502550428220357240678474749173460918689301289 : Int) * 25868692641654543049345121497329360290679931640625 * 5086127470055635859765625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P03LogP2 * (q11EdgeS005G017082P03LogY ^ 2)) = N3.frac (31579103797534429256502550428220357240678474749173460918689301289) (131571468259145264609702935445623945756072529107190239632189273834228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131571468259145264609702935445623945756072529107190239632189273834228515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (131571468259145264609702935445623945756072529107190239632189273834228515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31579103797534429256502550428220357240678474749173460918689301289 : Int) * 131571468259145264609702935445623945756072529107190239632189273834228515625 = (31579103797534429256502550428220357240678474749173460918689301289 : Int) * 131571468259145264609702935445623945756072529107190239632189273834228515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P03LogP2 * (q11EdgeS005G017082P03LogY ^ 2)) = q11EdgeS005G017082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P03LogY ^ 2) 2 q11EdgeS005G017082P03LogP2 q11EdgeS005G017082P03LogP3 q11EdgeS005G017082P03LogP2_exact hBridge19
theorem q11EdgeS005G017082P03LogP4_exact : (q11EdgeS005G017082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P03LogP4 := by
  have hBridge1 : q11EdgeS005G017082P03LogP4 = N3.frac (99815901687209103393489852461570238720403797304045638751929146450259119648974934794081) (669189258988391900809052115297875857564893055568119185401834624043667101096385158598423004150390625) := by simp only [q11EdgeS005G017082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P03LogP3 = N3.frac (31579103797534429256502550428220357240678474749173460918689301289) (131571468259145264609702935445623945756072529107190239632189273834228515625) := by simp only [q11EdgeS005G017082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P03LogY = N3.frac (56221181323) (2255244436875) := by simp only [q11EdgeS005G017082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56221181323 : Int) * (56221181323 : Int) * (5086127470055635859765625 : Int) = (3160821229353644030329 : Int) * 2255244436875 * 2255244436875 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) = N3.frac (3160821229353644030329) (5086127470055635859765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P03LogY ^ 2) = (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) := pow_two q11EdgeS005G017082P03LogY
  have hBridge10 : (q11EdgeS005G017082P03LogY ^ 2) = N3.frac (3160821229353644030329) (5086127470055635859765625) := hBridge9.trans hBridge8
  have hInt11 : (131571468259145264609702935445623945756072529107190239632189273834228515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (669189258988391900809052115297875857564893055568119185401834624043667101096385158598423004150390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31579103797534429256502550428220357240678474749173460918689301289 : Int) * (3160821229353644030329 : Int) * (669189258988391900809052115297875857564893055568119185401834624043667101096385158598423004150390625 : Int) = (99815901687209103393489852461570238720403797304045638751929146450259119648974934794081 : Int) * 131571468259145264609702935445623945756072529107190239632189273834228515625 * 5086127470055635859765625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P03LogP3 * (q11EdgeS005G017082P03LogY ^ 2)) = N3.frac (99815901687209103393489852461570238720403797304045638751929146450259119648974934794081) (669189258988391900809052115297875857564893055568119185401834624043667101096385158598423004150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (669189258988391900809052115297875857564893055568119185401834624043667101096385158598423004150390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (669189258988391900809052115297875857564893055568119185401834624043667101096385158598423004150390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (99815901687209103393489852461570238720403797304045638751929146450259119648974934794081 : Int) * 669189258988391900809052115297875857564893055568119185401834624043667101096385158598423004150390625 = (99815901687209103393489852461570238720403797304045638751929146450259119648974934794081 : Int) * 669189258988391900809052115297875857564893055568119185401834624043667101096385158598423004150390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P03LogP3 * (q11EdgeS005G017082P03LogY ^ 2)) = q11EdgeS005G017082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P03LogY ^ 2) 3 q11EdgeS005G017082P03LogP3 q11EdgeS005G017082P03LogP4 q11EdgeS005G017082P03LogP3_exact hBridge19
theorem q11EdgeS005G017082P03LogP5_exact : (q11EdgeS005G017082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P03LogP5 := by
  have hBridge1 : q11EdgeS005G017082P03LogP5 = N3.frac (315500221080006749531786524488461339427123398779842673196881395109016426711845520785072900019627778533682649) (3403581872807035377600175869121275590277904767523168121944082359309170303229482779560715794459620155976153910160064697265625) := by simp only [q11EdgeS005G017082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P03LogP4 = N3.frac (99815901687209103393489852461570238720403797304045638751929146450259119648974934794081) (669189258988391900809052115297875857564893055568119185401834624043667101096385158598423004150390625) := by simp only [q11EdgeS005G017082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P03LogY = N3.frac (56221181323) (2255244436875) := by simp only [q11EdgeS005G017082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56221181323 : Int) * (56221181323 : Int) * (5086127470055635859765625 : Int) = (3160821229353644030329 : Int) * 2255244436875 * 2255244436875 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) = N3.frac (3160821229353644030329) (5086127470055635859765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P03LogY ^ 2) = (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) := pow_two q11EdgeS005G017082P03LogY
  have hBridge10 : (q11EdgeS005G017082P03LogY ^ 2) = N3.frac (3160821229353644030329) (5086127470055635859765625) := hBridge9.trans hBridge8
  have hInt11 : (669189258988391900809052115297875857564893055568119185401834624043667101096385158598423004150390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3403581872807035377600175869121275590277904767523168121944082359309170303229482779560715794459620155976153910160064697265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (99815901687209103393489852461570238720403797304045638751929146450259119648974934794081 : Int) * (3160821229353644030329 : Int) * (3403581872807035377600175869121275590277904767523168121944082359309170303229482779560715794459620155976153910160064697265625 : Int) = (315500221080006749531786524488461339427123398779842673196881395109016426711845520785072900019627778533682649 : Int) * 669189258988391900809052115297875857564893055568119185401834624043667101096385158598423004150390625 * 5086127470055635859765625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P03LogP4 * (q11EdgeS005G017082P03LogY ^ 2)) = N3.frac (315500221080006749531786524488461339427123398779842673196881395109016426711845520785072900019627778533682649) (3403581872807035377600175869121275590277904767523168121944082359309170303229482779560715794459620155976153910160064697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3403581872807035377600175869121275590277904767523168121944082359309170303229482779560715794459620155976153910160064697265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3403581872807035377600175869121275590277904767523168121944082359309170303229482779560715794459620155976153910160064697265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (315500221080006749531786524488461339427123398779842673196881395109016426711845520785072900019627778533682649 : Int) * 3403581872807035377600175869121275590277904767523168121944082359309170303229482779560715794459620155976153910160064697265625 = (315500221080006749531786524488461339427123398779842673196881395109016426711845520785072900019627778533682649 : Int) * 3403581872807035377600175869121275590277904767523168121944082359309170303229482779560715794459620155976153910160064697265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P03LogP4 * (q11EdgeS005G017082P03LogY ^ 2)) = q11EdgeS005G017082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P03LogY ^ 2) 4 q11EdgeS005G017082P03LogP4 q11EdgeS005G017082P03LogP5 q11EdgeS005G017082P03LogP4_exact hBridge19
theorem q11EdgeS005G017082P03LogP6_exact : (q11EdgeS005G017082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P03LogP6 := by
  have hBridge1 : q11EdgeS005G017082P03LogP6 = N3.frac (997239796655453411135780768966200787422777260396869009444136254169602250340672825335462271790713119612391839315212182871017061521) (17311051259867269847050392690612906145157684764580369150715974690125482667554052471759257397040588700056802505737611141967136063612997531890869140625) := by simp only [q11EdgeS005G017082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082P03LogP5 = N3.frac (315500221080006749531786524488461339427123398779842673196881395109016426711845520785072900019627778533682649) (3403581872807035377600175869121275590277904767523168121944082359309170303229482779560715794459620155976153910160064697265625) := by simp only [q11EdgeS005G017082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P03LogY = N3.frac (56221181323) (2255244436875) := by simp only [q11EdgeS005G017082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (56221181323 : Int) * (56221181323 : Int) * (5086127470055635859765625 : Int) = (3160821229353644030329 : Int) * 2255244436875 * 2255244436875 := by decide +kernel
  have hBridge8 : (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) = N3.frac (3160821229353644030329) (5086127470055635859765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P03LogY ^ 2) = (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) := pow_two q11EdgeS005G017082P03LogY
  have hBridge10 : (q11EdgeS005G017082P03LogY ^ 2) = N3.frac (3160821229353644030329) (5086127470055635859765625) := hBridge9.trans hBridge8
  have hInt11 : (3403581872807035377600175869121275590277904767523168121944082359309170303229482779560715794459620155976153910160064697265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (17311051259867269847050392690612906145157684764580369150715974690125482667554052471759257397040588700056802505737611141967136063612997531890869140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (315500221080006749531786524488461339427123398779842673196881395109016426711845520785072900019627778533682649 : Int) * (3160821229353644030329 : Int) * (17311051259867269847050392690612906145157684764580369150715974690125482667554052471759257397040588700056802505737611141967136063612997531890869140625 : Int) = (997239796655453411135780768966200787422777260396869009444136254169602250340672825335462271790713119612391839315212182871017061521 : Int) * 3403581872807035377600175869121275590277904767523168121944082359309170303229482779560715794459620155976153910160064697265625 * 5086127470055635859765625 := by decide +kernel
  have hBridge15 : (q11EdgeS005G017082P03LogP5 * (q11EdgeS005G017082P03LogY ^ 2)) = N3.frac (997239796655453411135780768966200787422777260396869009444136254169602250340672825335462271790713119612391839315212182871017061521) (17311051259867269847050392690612906145157684764580369150715974690125482667554052471759257397040588700056802505737611141967136063612997531890869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17311051259867269847050392690612906145157684764580369150715974690125482667554052471759257397040588700056802505737611141967136063612997531890869140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (17311051259867269847050392690612906145157684764580369150715974690125482667554052471759257397040588700056802505737611141967136063612997531890869140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (997239796655453411135780768966200787422777260396869009444136254169602250340672825335462271790713119612391839315212182871017061521 : Int) * 17311051259867269847050392690612906145157684764580369150715974690125482667554052471759257397040588700056802505737611141967136063612997531890869140625 = (997239796655453411135780768966200787422777260396869009444136254169602250340672825335462271790713119612391839315212182871017061521 : Int) * 17311051259867269847050392690612906145157684764580369150715974690125482667554052471759257397040588700056802505737611141967136063612997531890869140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G017082P03LogP5 * (q11EdgeS005G017082P03LogY ^ 2)) = q11EdgeS005G017082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P03LogY ^ 2) 5 q11EdgeS005G017082P03LogP5 q11EdgeS005G017082P03LogP6 q11EdgeS005G017082P03LogP5_exact hBridge19
def q11EdgeS005G017082P03LogPositive : QI := ⟨((27415499491 : Rat) / 549755813888), ((6853874873 : Rat) / 137438953472)⟩
theorem q11EdgeS005G017082P03LogPositive_exact : logPos q11EdgeS005G017082P03LogArgument q11EdgeS005G017082P03LogK = q11EdgeS005G017082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G017082P03LogArgument q11EdgeS005G017082P03LogK q11EdgeS005G017082P03LogDown q11EdgeS005G017082P03LogUp q11EdgeS005G017082P03LogY q11EdgeS005G017082P03LogH0 q11EdgeS005G017082P03LogP6 q11EdgeS005G017082P03LogPositive
    q11EdgeS005G017082P03LogDown_exact q11EdgeS005G017082P03LogUp_exact q11EdgeS005G017082P03LogY_exact q11EdgeS005G017082P03LogH0_exact q11EdgeS005G017082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P03LogDown = N3.frac (1155732809099) (1099511627776) := by simp only [q11EdgeS005G017082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P03LogUp = N3.frac (288933202275) (274877906944) := by simp only [q11EdgeS005G017082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P03LogY = N3.frac (56221181323) (2255244436875) := by simp only [q11EdgeS005G017082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G017082P03LogH0 = N3.frac (87376704757987584875637688984168407566995767230599613002946762983053323893226965227706253730621957989593490748357199142785556) (87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375) := by simp only [q11EdgeS005G017082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082P03LogP6 = N3.frac (997239796655453411135780768966200787422777260396869009444136254169602250340672825335462271790713119612391839315212182871017061521) (17311051259867269847050392690612906145157684764580369150715974690125482667554052471759257397040588700056802505737611141967136063612997531890869140625) := by simp only [q11EdgeS005G017082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1155732809099 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G017082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2255244436875 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2255244436875 ≤ (56221181323 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G017082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (197014999825147616309482198166005954988401398429483403712036489333576667326276362383923183794865443792164916203546454198658466339111328125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (56221181323 : Int) * (87376704757987584875637688984168407566995767230599613002946762983053323893226965227706253730621957989593490748357199142785556 : Int) * (197014999825147616309482198166005954988401398429483403712036489333576667326276362383923183794865443792164916203546454198658466339111328125 : Int) = (4912421561605056841876078917631611718192234299845042396652298494986145298778961503659889274370342297698224190423913057378966911181370588 : Int) * 2255244436875 * 87358601402047241358404513974112740150466222366427981796564780555602037782890058008725038724463584003387950360774993896484375 := by decide +kernel
  have hBridge21 : (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogH0) = N3.frac (4912421561605056841876078917631611718192234299845042396652298494986145298778961503659889274370342297698224190423913057378966911181370588) (197014999825147616309482198166005954988401398429483403712036489333576667326276362383923183794865443792164916203546454198658466339111328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (197014999825147616309482198166005954988401398429483403712036489333576667326276362383923183794865443792164916203546454198658466339111328125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (197014999825147616309482198166005954988401398429483403712036489333576667326276362383923183794865443792164916203546454198658466339111328125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (4912421561605056841876078917631611718192234299845042396652298494986145298778961503659889274370342297698224190423913057378966911181370588 : Int) * (197014999825147616309482198166005954988401398429483403712036489333576667326276362383923183794865443792164916203546454198658466339111328125 : Int) = (9824843123210113683752157835263223436384468599690084793304596989972290597557923007319778548740684595396448380847826114757933822362741176 : Int) * 1 * 197014999825147616309482198166005954988401398429483403712036489333576667326276362383923183794865443792164916203546454198658466339111328125 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogH0)) = N3.frac (9824843123210113683752157835263223436384468599690084793304596989972290597557923007319778548740684595396448380847826114757933822362741176) (197014999825147616309482198166005954988401398429483403712036489333576667326276362383923183794865443792164916203546454198658466339111328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (17311051259867269847050392690612906145157684764580369150715974690125482667554052471759257397040588700056802505737611141967136063612997531890869140625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (39040652050273620273454830243288919617943369784974821570986070343098796781675511900296908288956980754378091847565307796373399451539398796739988029003143310546875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (56221181323 : Int) * (997239796655453411135780768966200787422777260396869009444136254169602250340672825335462271790713119612391839315212182871017061521 : Int) * (39040652050273620273454830243288919617943369784974821570986070343098796781675511900296908288956980754378091847565307796373399451539398796739988029003143310546875 : Int) = (56065999430277895184243597985225145728121338217013559521438183784787222911191805435003732684371190205203269075866024285410084937198787172283 : Int) * 2255244436875 * 17311051259867269847050392690612906145157684764580369150715974690125482667554052471759257397040588700056802505737611141967136063612997531890869140625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogP6) = N3.frac (56065999430277895184243597985225145728121338217013559521438183784787222911191805435003732684371190205203269075866024285410084937198787172283) (39040652050273620273454830243288919617943369784974821570986070343098796781675511900296908288956980754378091847565307796373399451539398796739988029003143310546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2255244436875 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (56221181323 : Int) * (56221181323 : Int) * (5086127470055635859765625 : Int) = (3160821229353644030329 : Int) * 2255244436875 * 2255244436875 := by decide +kernel
  have hBridge36 : (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) = N3.frac (3160821229353644030329) (5086127470055635859765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G017082P03LogY ^ 2) = (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogY) := pow_two q11EdgeS005G017082P03LogY
  have hBridge38 : (q11EdgeS005G017082P03LogY ^ 2) = N3.frac (3160821229353644030329) (5086127470055635859765625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5086127470055635859765625 - (3160821229353644030329 : Int) * 1) * (5086127470055635859765625 : Int) = (5082966648826282215735296 : Int) * 1 * 5086127470055635859765625 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G017082P03LogY ^ 2)) = N3.frac (5082966648826282215735296) (5086127470055635859765625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39040652050273620273454830243288919617943369784974821570986070343098796781675511900296908288956980754378091847565307796373399451539398796739988029003143310546875 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5086127470055635859765625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (39016389873886019063626394253706591732247021907557214639754423411406653556636542949607999904455099634855153973513720025000000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5082966648826282215735296 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (56065999430277895184243597985225145728121338217013559521438183784787222911191805435003732684371190205203269075866024285410084937198787172283 : Int) * 5086127470055635859765625 * (39016389873886019063626394253706591732247021907557214639754423411406653556636542949607999904455099634855153973513720025000000000000000000000000000000000000000000 : Int) = (56065999430277895184243597985225145728121338217013559521438183784787222911191805435003732684371190205203269075866024285410084937198787172283 : Int) * 39040652050273620273454830243288919617943369784974821570986070343098796781675511900296908288956980754378091847565307796373399451539398796739988029003143310546875 * (5082966648826282215735296 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogP6) / ((1 : Rat) - (q11EdgeS005G017082P03LogY ^ 2))) = N3.frac (56065999430277895184243597985225145728121338217013559521438183784787222911191805435003732684371190205203269075866024285410084937198787172283) (39016389873886019063626394253706591732247021907557214639754423411406653556636542949607999904455099634855153973513720025000000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (39016389873886019063626394253706591732247021907557214639754423411406653556636542949607999904455099634855153973513720025000000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (19508194936943009531813197126853295866123510953778607319877211705703326778318271474803999952227549817427576986756860012500000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (56065999430277895184243597985225145728121338217013559521438183784787222911191805435003732684371190205203269075866024285410084937198787172283 : Int) * (19508194936943009531813197126853295866123510953778607319877211705703326778318271474803999952227549817427576986756860012500000000000000000000000000000000000000000 : Int) = (56065999430277895184243597985225145728121338217013559521438183784787222911191805435003732684371190205203269075866024285410084937198787172283 : Int) * 1 * 39016389873886019063626394253706591732247021907557214639754423411406653556636542949607999904455099634855153973513720025000000000000000000000000000000000000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogP6) / ((1 : Rat) - (q11EdgeS005G017082P03LogY ^ 2)))) = N3.frac (56065999430277895184243597985225145728121338217013559521438183784787222911191805435003732684371190205203269075866024285410084937198787172283) (19508194936943009531813197126853295866123510953778607319877211705703326778318271474803999952227549817427576986756860012500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G017082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G017082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G017082P03LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G017082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((288933202275 : Int) * 1099511627776 - (1155732809099 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G017082P03LogUp - q11EdgeS005G017082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1155732809099 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1155732809099 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1155732809099 : Int) = (1 : Int) * 1099511627776 * (1155732809099 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G017082P03LogUp - q11EdgeS005G017082P03LogDown) / q11EdgeS005G017082P03LogDown) = N3.frac (1) (1155732809099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (197014999825147616309482198166005954988401398429483403712036489333576667326276362383923183794865443792164916203546454198658466339111328125 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (19508194936943009531813197126853295866123510953778607319877211705703326778318271474803999952227549817427576986756860012500000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (136557364558601066722692379887973071062864576676450251239140481939923287448227900323627999665592848721993038907298020087500000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((9824843123210113683752157835263223436384468599690084793304596989972290597557923007319778548740684595396448380847826114757933822362741176 : Int) * 19508194936943009531813197126853295866123510953778607319877211705703326778318271474803999952227549817427576986756860012500000000000000000000000000000000000000000 - (56065999430277895184243597985225145728121338217013559521438183784787222911191805435003732684371190205203269075866024285410084937198787172283 : Int) * 197014999825147616309482198166005954988401398429483403712036489333576667326276362383923183794865443792164916203546454198658466339111328125) * (136557364558601066722692379887973071062864576676450251239140481939923287448227900323627999665592848721993038907298020087500000000000000000000000000000000000000000 : Int) = (6809911353440080321775498404280503270047567306938152378087995996817851043843375473452506780690431078396882553942831945309222179351921855534854414743020168305123 : Int) * 197014999825147616309482198166005954988401398429483403712036489333576667326276362383923183794865443792164916203546454198658466339111328125 * 19508194936943009531813197126853295866123510953778607319877211705703326778318271474803999952227549817427576986756860012500000000000000000000000000000000000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogP6) / ((1 : Rat) - (q11EdgeS005G017082P03LogY ^ 2))))) = N3.frac (6809911353440080321775498404280503270047567306938152378087995996817851043843375473452506780690431078396882553942831945309222179351921855534854414743020168305123) (136557364558601066722692379887973071062864576676450251239140481939923287448227900323627999665592848721993038907298020087500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G017082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (136557364558601066722692379887973071062864576676450251239140481939923287448227900323627999665592848721993038907298020087500000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (136557364558601066722692379887973071062864576676450251239140481939923287448227900323627999665592848721993038907298020087500000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((6809911353440080321775498404280503270047567306938152378087995996817851043843375473452506780690431078396882553942831945309222179351921855534854414743020168305123 : Int) * 1 + (0 : Int) * 136557364558601066722692379887973071062864576676450251239140481939923287448227900323627999665592848721993038907298020087500000000000000000000000000000000000000000) * (136557364558601066722692379887973071062864576676450251239140481939923287448227900323627999665592848721993038907298020087500000000000000000000000000000000000000000 : Int) = (6809911353440080321775498404280503270047567306938152378087995996817851043843375473452506780690431078396882553942831945309222179351921855534854414743020168305123 : Int) * 136557364558601066722692379887973071062864576676450251239140481939923287448227900323627999665592848721993038907298020087500000000000000000000000000000000000000000 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogP6) / ((1 : Rat) - (q11EdgeS005G017082P03LogY ^ 2))))) + ((q11EdgeS005G017082P03LogK : Rat) * L2.lo)) = N3.frac (6809911353440080321775498404280503270047567306938152378087995996817851043843375473452506780690431078396882553942831945309222179351921855534854414743020168305123) (136557364558601066722692379887973071062864576676450251239140481939923287448227900323627999665592848721993038907298020087500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (197014999825147616309482198166005954988401398429483403712036489333576667326276362383923183794865443792164916203546454198658466339111328125 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (19508194936943009531813197126853295866123510953778607319877211705703326778318271474803999952227549817427576986756860012500000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((9824843123210113683752157835263223436384468599690084793304596989972290597557923007319778548740684595396448380847826114757933822362741176 : Int) * 19508194936943009531813197126853295866123510953778607319877211705703326778318271474803999952227549817427576986756860012500000000000000000000000000000000000000000 + (56065999430277895184243597985225145728121338217013559521438183784787222911191805435003732684371190205203269075866024285410084937198787172283 : Int) * 197014999825147616309482198166005954988401398429483403712036489333576667326276362383923183794865443792164916203546454198658466339111328125) * (27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000 : Int) = (1361982270688016064512084479260878760525395535746260883656338946371208175428702009287905580289423270897386962304805721636413589282809239106119120772760637743417 : Int) * 197014999825147616309482198166005954988401398429483403712036489333576667326276362383923183794865443792164916203546454198658466339111328125 * 19508194936943009531813197126853295866123510953778607319877211705703326778318271474803999952227549817427576986756860012500000000000000000000000000000000000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogP6) / ((1 : Rat) - (q11EdgeS005G017082P03LogY ^ 2))))) = N3.frac (1361982270688016064512084479260878760525395535746260883656338946371208175428702009287905580289423270897386962304805721636413589282809239106119120772760637743417) (27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1155732809099 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1361982270688016064512084479260878760525395535746260883656338946371208175428702009287905580289423270897386962304805721636413589282809239106119120772760637743417 : Int) * 1155732809099 + (1 : Int) * 27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000) * (27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000 : Int) = (1361982270711647368128888451368652403160580969503112513705859967516611615554273210336342746496868300242903718192967454136413589282809239106119120772760637743417 : Int) * 27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000 * 1155732809099 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogP6) / ((1 : Rat) - (q11EdgeS005G017082P03LogY ^ 2))))) + ((q11EdgeS005G017082P03LogUp - q11EdgeS005G017082P03LogDown) / q11EdgeS005G017082P03LogDown)) = N3.frac (1361982270711647368128888451368652403160580969503112513705859967516611615554273210336342746496868300242903718192967454136413589282809239106119120772760637743417) (27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G017082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1361982270711647368128888451368652403160580969503112513705859967516611615554273210336342746496868300242903718192967454136413589282809239106119120772760637743417 : Int) * 1 + (0 : Int) * 27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000) * (27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000 : Int) = (1361982270711647368128888451368652403160580969503112513705859967516611615554273210336342746496868300242903718192967454136413589282809239106119120772760637743417 : Int) * 27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogP6) / ((1 : Rat) - (q11EdgeS005G017082P03LogY ^ 2))))) + ((q11EdgeS005G017082P03LogUp - q11EdgeS005G017082P03LogDown) / q11EdgeS005G017082P03LogDown)) + ((q11EdgeS005G017082P03LogK : Rat) * L2.hi)) = N3.frac (1361982270711647368128888451368652403160580969503112513705859967516611615554273210336342746496868300242903718192967454136413589282809239106119120772760637743417) (27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (136557364558601066722692379887973071062864576676450251239140481939923287448227900323627999665592848721993038907298020087500000000000000000000000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (54830998982 : Int) * 136557364558601066722692379887973071062864576676450251239140481939923287448227900323627999665592848721993038907298020087500000000000000000000000000000000000000000 ≤ (6809911353440080321775498404280503270047567306938152378087995996817851043843375473452506780690431078396882553942831945309222179351921855534854414743020168305123 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (6809911353440080321775498404280503270047567306938152378087995996817851043843375473452506780690431078396882553942831945309222179351921855534854414743020168305123 : Int) * 1099511627776 < ((54830998982 : Int)+1) * 136557364558601066722692379887973071062864576676450251239140481939923287448227900323627999665592848721993038907298020087500000000000000000000000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogP6) / ((1 : Rat) - (q11EdgeS005G017082P03LogY ^ 2))))) + ((q11EdgeS005G017082P03LogK : Rat) * L2.lo))) = N3.frac (54830998982) 1099511627776 := root129_rdn_cert (54830998982 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((54830998984 : Int)-1) * 27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000 < (1361982270711647368128888451368652403160580969503112513705859967516611615554273210336342746496868300242903718192967454136413589282809239106119120772760637743417 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1361982270711647368128888451368652403160580969503112513705859967516611615554273210336342746496868300242903718192967454136413589282809239106119120772760637743417 : Int) * 1099511627776 ≤ (54830998984 : Int) * 27311472911720213344538475977594614212572915335290050247828096387984657489645580064725599933118569744398607781459604017500000000000000000000000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogP6) / ((1 : Rat) - (q11EdgeS005G017082P03LogY ^ 2))))) + ((q11EdgeS005G017082P03LogUp - q11EdgeS005G017082P03LogDown) / q11EdgeS005G017082P03LogDown)) + ((q11EdgeS005G017082P03LogK : Rat) * L2.hi))) = N3.frac (54830998984) 1099511627776 := root129_rup_cert (54830998984 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G017082P03LogPositive.lo = N3.frac (27415499491) (549755813888) := by simp only [q11EdgeS005G017082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G017082P03LogPositive.hi = N3.frac (6853874873) (137438953472) := by simp only [q11EdgeS005G017082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (54830998982 : Int) * 549755813888 = (27415499491 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogH0)) - ((2 : Rat) * ((q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogP6) / ((1 : Rat) - (q11EdgeS005G017082P03LogY ^ 2))))) + ((q11EdgeS005G017082P03LogK : Rat) * L2.lo))) = q11EdgeS005G017082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (54830998984 : Int) * 137438953472 = (6853874873 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogH0)) + ((2 : Rat) * ((q11EdgeS005G017082P03LogY * q11EdgeS005G017082P03LogP6) / ((1 : Rat) - (q11EdgeS005G017082P03LogY ^ 2))))) + ((q11EdgeS005G017082P03LogUp - q11EdgeS005G017082P03LogDown) / q11EdgeS005G017082P03LogDown)) + ((q11EdgeS005G017082P03LogK : Rat) * L2.hi))) = q11EdgeS005G017082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G017082P03LogValue : QI := ⟨((27415499491 : Rat) / 549755813888), ((6853874873 : Rat) / 137438953472)⟩
theorem q11EdgeS005G017082P03LogValue_exact : logI q11EdgeS005G017082P03LogArgument = q11EdgeS005G017082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G017082P03LogArgument q11EdgeS005G017082P03LogK q11EdgeS005G017082P03LogPositive q11EdgeS005G017082P03LogValue q11EdgeS005G017082P03LogK_exact q11EdgeS005G017082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P03LogArgument = N3.frac (1355434949923532847408090561022405939918321) (1289499161399350978936212262680515251562500) := by simp only [q11EdgeS005G017082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1289499161399350978936212262680515251562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1289499161399350978936212262680515251562500 < (1355434949923532847408090561022405939918321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G017082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P03LogPositive.lo = N3.frac (27415499491) (549755813888) := by simp only [q11EdgeS005G017082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G017082P03LogPositive.hi = N3.frac (6853874873) (137438953472) := by simp only [q11EdgeS005G017082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G017082P03LogValue.lo = N3.frac (27415499491) (549755813888) := by simp only [q11EdgeS005G017082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G017082P03LogValue.hi = N3.frac (6853874873) (137438953472) := by simp only [q11EdgeS005G017082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (27415499491 : Int) * 549755813888 = (27415499491 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G017082P03LogPositive.lo = q11EdgeS005G017082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6853874873 : Int) * 137438953472 = (6853874873 : Int) * 137438953472 := by decide +kernel
  have hBridge20 : q11EdgeS005G017082P03LogPositive.hi = q11EdgeS005G017082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G017082P03AtanMagnitude : Rat := ((81349515771268454361 : Rat) / 1161385898918750000000)
def q11EdgeS005G017082P03AtanReduced : Rat := ((81349515771268454361 : Rat) / 1161385898918750000000)
def q11EdgeS005G017082P03AtanRatio : Rat := ((81349515771268454361 : Rat) / 1161385898918750000000)
def q11EdgeS005G017082P03AtanDown : Rat := ((77015519637 : Rat) / 1099511627776)
def q11EdgeS005G017082P03AtanUp : Rat := ((38507759819 : Rat) / 549755813888)
def q11EdgeS005G017082P03AtanIndex : Nat := 0
theorem q11EdgeS005G017082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G017082P03AtanArgument = q11EdgeS005G017082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G017082P03AtanArgument = N3.frac (-81349515771268454361) (1161385898918750000000) := by simp only [q11EdgeS005G017082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1161385898918750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-81349515771268454361 : Int) * 1 < (0 : Int) * 1161385898918750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G017082P03AtanArgument) = N3.frac (81349515771268454361) (1161385898918750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-81349515771268454361) (1161385898918750000000))
  have hBridge8 : q11EdgeS005G017082P03AtanMagnitude = N3.frac (81349515771268454361) (1161385898918750000000) := by simp only [q11EdgeS005G017082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (81349515771268454361 : Int) * 1161385898918750000000 = (81349515771268454361 : Int) * 1161385898918750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G017082P03AtanArgument) = q11EdgeS005G017082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G017082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082P03AtanMagnitude = q11EdgeS005G017082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G017082P03AtanMagnitude = N3.frac (81349515771268454361) (1161385898918750000000) := by simp only [q11EdgeS005G017082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1161385898918750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (81349515771268454361 : Int) * 1 ≤ (1 : Int) * 1161385898918750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G017082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082P03AtanReduced = N3.frac (81349515771268454361) (1161385898918750000000) := by simp only [q11EdgeS005G017082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (81349515771268454361 : Int) * 1161385898918750000000 = (81349515771268454361 : Int) * 1161385898918750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G017082P03AtanMagnitude = q11EdgeS005G017082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G017082P03AtanIndex_exact : atIdx q11EdgeS005G017082P03AtanReduced = q11EdgeS005G017082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G017082P03AtanReduced = N3.frac (81349515771268454361) (1161385898918750000000) := by simp only [q11EdgeS005G017082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1161385898918750000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (81349515771268454361 : Int) * 8 < (1 : Int) * 1161385898918750000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G017082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G017082P03AtanIndex]
theorem q11EdgeS005G017082P03AtanRatio_exact : (q11EdgeS005G017082P03AtanReduced - (q11EdgeS005G017082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082P03AtanReduced * ((q11EdgeS005G017082P03AtanIndex : Rat) / 4)) = q11EdgeS005G017082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G017082P03AtanReduced = N3.frac (81349515771268454361) (1161385898918750000000) := by simp only [q11EdgeS005G017082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G017082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G017082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G017082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G017082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((81349515771268454361 : Int) * 1 - (0 : Int) * 1161385898918750000000) * (1161385898918750000000 : Int) = (81349515771268454361 : Int) * 1161385898918750000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G017082P03AtanReduced - ((q11EdgeS005G017082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (81349515771268454361) (1161385898918750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (81349515771268454361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1161385898918750000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G017082P03AtanReduced * ((q11EdgeS005G017082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G017082P03AtanReduced * ((q11EdgeS005G017082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (81349515771268454361 : Int) * 1 * (1161385898918750000000 : Int) = (81349515771268454361 : Int) * 1161385898918750000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G017082P03AtanReduced - ((q11EdgeS005G017082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P03AtanReduced * ((q11EdgeS005G017082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (81349515771268454361) (1161385898918750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G017082P03AtanRatio = N3.frac (81349515771268454361) (1161385898918750000000) := by simp only [q11EdgeS005G017082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1161385898918750000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (81349515771268454361 : Int) * 1161385898918750000000 = (81349515771268454361 : Int) * 1161385898918750000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082P03AtanReduced - ((q11EdgeS005G017082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082P03AtanReduced * ((q11EdgeS005G017082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082P03AtanDown_exact : rdn q11EdgeS005G017082P03AtanRatio = q11EdgeS005G017082P03AtanDown := by
  have hBridge1 : q11EdgeS005G017082P03AtanRatio = N3.frac (81349515771268454361) (1161385898918750000000) := by simp only [q11EdgeS005G017082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1161385898918750000000 : Nat) := by decide +kernel
  have hInt3 : (77015519637 : Int) * 1161385898918750000000 ≤ (81349515771268454361 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (81349515771268454361 : Int) * 1099511627776 < ((77015519637 : Int)+1) * 1161385898918750000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G017082P03AtanRatio) = N3.frac (77015519637) 1099511627776 := root129_rdn_cert (77015519637 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P03AtanDown = N3.frac (77015519637) (1099511627776) := by simp only [q11EdgeS005G017082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (77015519637 : Int) * 1099511627776 = (77015519637 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G017082P03AtanRatio) = q11EdgeS005G017082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G017082P03AtanUp_exact : rup q11EdgeS005G017082P03AtanRatio = q11EdgeS005G017082P03AtanUp := by
  have hBridge1 : q11EdgeS005G017082P03AtanRatio = N3.frac (81349515771268454361) (1161385898918750000000) := by simp only [q11EdgeS005G017082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1161385898918750000000 : Nat) := by decide +kernel
  have hInt3 : ((77015519638 : Int)-1) * 1161385898918750000000 < (81349515771268454361 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (81349515771268454361 : Int) * 1099511627776 ≤ (77015519638 : Int) * 1161385898918750000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G017082P03AtanRatio) = N3.frac (77015519638) 1099511627776 := root129_rup_cert (77015519638 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G017082P03AtanUp = N3.frac (38507759819) (549755813888) := by simp only [q11EdgeS005G017082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (77015519638 : Int) * 549755813888 = (38507759819 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G017082P03AtanRatio) = q11EdgeS005G017082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G017082P03AtanH0 : Rat := ((141792152836097759795221805470862089769339452067973549452016611528039456670082305985081818410788916158847245973613250162051 : Rat) / (55 * 2 ^ 400))
def q11EdgeS005G017082P03AtanH1 : Rat := ((117134658994093211039731265689045253156226253726706497523365490955569751407409622936252643597115823 : Rat) / (165 * 2 ^ 320))
def q11EdgeS005G017082P03AtanH2 : Rat := ((19367465083350302299335836673283076171286659963982564136346958662176673651 : Rat) / (55 * 2 ^ 240))
def q11EdgeS005G017082P03AtanH3 : Rat := ((16015415720985608684442637953123853615272843241431 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G017082P03AtanH4 : Rat := ((13244801503376306728262015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G017082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082P03AtanP1 : Rat := ((5931390264957132611769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G017082P03AtanP2 : Rat := ((35181390475228243806523179670543747277309361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G017082P03AtanP3 : Rat := ((208674556972424394643050116679118539464015233739364695404922469609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G017082P03AtanP4 : Rat := ((1237730235770480594586636767491179047740204652331293665930643813053363083131815698228321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G017082P03AtanP5 : Rat := ((7341461071092125110560568666730650801861596871838132568898304933119277590544500643440826255811171224813709849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G017082P03AtanP6 : Rat := ((43545070727637594537023726464428987848199442701544459644308147275884150190862460603487023593510373478324889440172314904251528612881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G017082P03AtanH6_exact : hsum (-q11EdgeS005G017082P03AtanDown ^ 2) 6 0 = q11EdgeS005G017082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G017082P03AtanDown = N3.frac (77015519637) (1099511627776) := by simp only [q11EdgeS005G017082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77015519637 : Int) * (77015519637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5931390264957132611769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P03AtanDown ^ 2) = (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) := pow_two q11EdgeS005G017082P03AtanDown
  have hBridge8 : (q11EdgeS005G017082P03AtanDown ^ 2) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P03AtanDown ^ 2)) = N3.frac (-5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G017082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G017082P03AtanH5_exact : hsum (-q11EdgeS005G017082P03AtanDown ^ 2) 5 1 = q11EdgeS005G017082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G017082P03AtanDown = N3.frac (77015519637) (1099511627776) := by simp only [q11EdgeS005G017082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77015519637 : Int) * (77015519637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5931390264957132611769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P03AtanDown ^ 2) = (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) := pow_two q11EdgeS005G017082P03AtanDown
  have hBridge8 : (q11EdgeS005G017082P03AtanDown ^ 2) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P03AtanDown ^ 2)) = N3.frac (-5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5931390264957132611769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH6)) = q11EdgeS005G017082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P03AtanDown ^ 2) 5 0 q11EdgeS005G017082P03AtanH6 q11EdgeS005G017082P03AtanH5 q11EdgeS005G017082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1a0a3713d880d3a0 : q11EdgeS005G017082P03AtanH4 = N3.frac (13244801503376306728262015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P03AtanH4_exact : hsum (-q11EdgeS005G017082P03AtanDown ^ 2) 4 2 = q11EdgeS005G017082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G017082P03AtanDown = N3.frac (77015519637) (1099511627776) := by simp only [q11EdgeS005G017082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77015519637 : Int) * (77015519637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5931390264957132611769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P03AtanDown ^ 2) = (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) := pow_two q11EdgeS005G017082P03AtanDown
  have hBridge8 : (q11EdgeS005G017082P03AtanDown ^ 2) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P03AtanDown ^ 2)) = N3.frac (-5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P03AtanH4 = N3.frac (13244801503376306728262015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a0a3713d880d3a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5931390264957132611769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5931390264957132611769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH5) = N3.frac (-5931390264957132611769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5931390264957132611769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13244801503376306728262015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH5)) = N3.frac (13244801503376306728262015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13244801503376306728262015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13244801503376306728262015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH5)) = q11EdgeS005G017082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P03AtanDown ^ 2) 4 1 q11EdgeS005G017082P03AtanH5 q11EdgeS005G017082P03AtanH4 q11EdgeS005G017082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_37b1c4af134cb8e9 : q11EdgeS005G017082P03AtanH3 = N3.frac (16015415720985608684442637953123853615272843241431) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P03AtanH3_exact : hsum (-q11EdgeS005G017082P03AtanDown ^ 2) 3 3 = q11EdgeS005G017082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G017082P03AtanDown = N3.frac (77015519637) (1099511627776) := by simp only [q11EdgeS005G017082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77015519637 : Int) * (77015519637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5931390264957132611769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P03AtanDown ^ 2) = (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) := pow_two q11EdgeS005G017082P03AtanDown
  have hBridge8 : (q11EdgeS005G017082P03AtanDown ^ 2) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P03AtanDown ^ 2)) = N3.frac (-5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P03AtanH3 = N3.frac (16015415720985608684442637953123853615272843241431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_37b1c4af134cb8e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P03AtanH4 = N3.frac (13244801503376306728262015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a0a3713d880d3a0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5931390264957132611769 : Int) * (13244801503376306728262015 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8728898522046202256842172393608514420344961615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH4) = N3.frac (-8728898522046202256842172393608514420344961615) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8728898522046202256842172393608514420344961615 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16015415720985608684442637953123853615272843241431 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH4)) = N3.frac (16015415720985608684442637953123853615272843241431) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16015415720985608684442637953123853615272843241431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16015415720985608684442637953123853615272843241431 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH4)) = q11EdgeS005G017082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P03AtanDown ^ 2) 3 2 q11EdgeS005G017082P03AtanH4 q11EdgeS005G017082P03AtanH3 q11EdgeS005G017082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_552f100d97de6a25 : q11EdgeS005G017082P03AtanH2 = N3.frac (19367465083350302299335836673283076171286659963982564136346958662176673651) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P03AtanH2_exact : hsum (-q11EdgeS005G017082P03AtanDown ^ 2) 2 4 = q11EdgeS005G017082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G017082P03AtanDown = N3.frac (77015519637) (1099511627776) := by simp only [q11EdgeS005G017082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77015519637 : Int) * (77015519637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5931390264957132611769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P03AtanDown ^ 2) = (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) := pow_two q11EdgeS005G017082P03AtanDown
  have hBridge8 : (q11EdgeS005G017082P03AtanDown ^ 2) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P03AtanDown ^ 2)) = N3.frac (-5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P03AtanH2 = N3.frac (19367465083350302299335836673283076171286659963982564136346958662176673651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_552f100d97de6a25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P03AtanH3 = N3.frac (16015415720985608684442637953123853615272843241431) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_37b1c4af134cb8e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5931390264957132611769 : Int) * (16015415720985608684442637953123853615272843241431 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-13570525842385065216087166977805500563132580329848880598141910408428777 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH3) = N3.frac (-13570525842385065216087166977805500563132580329848880598141910408428777) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-13570525842385065216087166977805500563132580329848880598141910408428777 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19367465083350302299335836673283076171286659963982564136346958662176673651 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH3)) = N3.frac (19367465083350302299335836673283076171286659963982564136346958662176673651) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19367465083350302299335836673283076171286659963982564136346958662176673651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19367465083350302299335836673283076171286659963982564136346958662176673651 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH3)) = q11EdgeS005G017082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P03AtanDown ^ 2) 2 3 q11EdgeS005G017082P03AtanH3 q11EdgeS005G017082P03AtanH2 q11EdgeS005G017082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_73f2fcb7e3b503b8 : q11EdgeS005G017082P03AtanH1 = N3.frac (117134658994093211039731265689045253156226253726706497523365490955569751407409622936252643597115823) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P03AtanH1_exact : hsum (-q11EdgeS005G017082P03AtanDown ^ 2) 1 5 = q11EdgeS005G017082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G017082P03AtanDown = N3.frac (77015519637) (1099511627776) := by simp only [q11EdgeS005G017082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77015519637 : Int) * (77015519637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5931390264957132611769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P03AtanDown ^ 2) = (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) := pow_two q11EdgeS005G017082P03AtanDown
  have hBridge8 : (q11EdgeS005G017082P03AtanDown ^ 2) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P03AtanDown ^ 2)) = N3.frac (-5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P03AtanH1 = N3.frac (117134658994093211039731265689045253156226253726706497523365490955569751407409622936252643597115823) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73f2fcb7e3b503b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P03AtanH2 = N3.frac (19367465083350302299335836673283076171286659963982564136346958662176673651) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_552f100d97de6a25
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-5931390264957132611769 : Int) * (19367465083350302299335836673283076171286659963982564136346958662176673651 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-114875993852281163998309383426704382307498334303134941240599158217444503508535771670090394798619 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH2) = N3.frac (-114875993852281163998309383426704382307498334303134941240599158217444503508535771670090394798619) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-114875993852281163998309383426704382307498334303134941240599158217444503508535771670090394798619 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117134658994093211039731265689045253156226253726706497523365490955569751407409622936252643597115823 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH2)) = N3.frac (117134658994093211039731265689045253156226253726706497523365490955569751407409622936252643597115823) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117134658994093211039731265689045253156226253726706497523365490955569751407409622936252643597115823 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117134658994093211039731265689045253156226253726706497523365490955569751407409622936252643597115823 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH2)) = q11EdgeS005G017082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P03AtanDown ^ 2) 1 4 q11EdgeS005G017082P03AtanH2 q11EdgeS005G017082P03AtanH1 q11EdgeS005G017082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_138ee6ecf9a8573c : q11EdgeS005G017082P03AtanH0 = N3.frac (141792152836097759795221805470862089769339452067973549452016611528039456670082305985081818410788916158847245973613250162051) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P03AtanH0_exact : hsum (-q11EdgeS005G017082P03AtanDown ^ 2) 0 6 = q11EdgeS005G017082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G017082P03AtanDown = N3.frac (77015519637) (1099511627776) := by simp only [q11EdgeS005G017082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77015519637 : Int) * (77015519637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5931390264957132611769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082P03AtanDown ^ 2) = (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) := pow_two q11EdgeS005G017082P03AtanDown
  have hBridge8 : (q11EdgeS005G017082P03AtanDown ^ 2) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082P03AtanDown ^ 2)) = N3.frac (-5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082P03AtanH0 = N3.frac (141792152836097759795221805470862089769339452067973549452016611528039456670082305985081818410788916158847245973613250162051) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_138ee6ecf9a8573c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G017082P03AtanH1 = N3.frac (117134658994093211039731265689045253156226253726706497523365490955569751407409622936252643597115823) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73f2fcb7e3b503b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-5931390264957132611769 : Int) * (117134658994093211039731265689045253156226253726706497523365490955569751407409622936252643597115823 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-231590458682212635853748989303563318794366537633743753669653081696162540843959719548676019618664570127428484887861973629 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH1) = N3.frac (-231590458682212635853748989303563318794366537633743753669653081696162540843959719548676019618664570127428484887861973629) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-231590458682212635853748989303563318794366537633743753669653081696162540843959719548676019618664570127428484887861973629 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141792152836097759795221805470862089769339452067973549452016611528039456670082305985081818410788916158847245973613250162051 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH1)) = N3.frac (141792152836097759795221805470862089769339452067973549452016611528039456670082305985081818410788916158847245973613250162051) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141792152836097759795221805470862089769339452067973549452016611528039456670082305985081818410788916158847245973613250162051 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141792152836097759795221805470862089769339452067973549452016611528039456670082305985081818410788916158847245973613250162051 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G017082P03AtanDown ^ 2)) * q11EdgeS005G017082P03AtanH1)) = q11EdgeS005G017082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G017082P03AtanDown ^ 2) 0 5 q11EdgeS005G017082P03AtanH1 q11EdgeS005G017082P03AtanH0 q11EdgeS005G017082P03AtanH1_exact hBridge33
theorem q11EdgeS005G017082P03AtanP0_exact : (q11EdgeS005G017082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G017082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_53ef59d75410be9c : q11EdgeS005G017082P03AtanP1 = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P03AtanP1_exact : (q11EdgeS005G017082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G017082P03AtanP1 = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_53ef59d75410be9c
  have hBridge2 : q11EdgeS005G017082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G017082P03AtanDown = N3.frac (77015519637) (1099511627776) := by simp only [q11EdgeS005G017082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77015519637 : Int) * (77015519637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5931390264957132611769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P03AtanDown ^ 2) = (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) := pow_two q11EdgeS005G017082P03AtanDown
  have hBridge10 : (q11EdgeS005G017082P03AtanDown ^ 2) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5931390264957132611769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5931390264957132611769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P03AtanP0 * (q11EdgeS005G017082P03AtanDown ^ 2)) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5931390264957132611769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5931390264957132611769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P03AtanP0 * (q11EdgeS005G017082P03AtanDown ^ 2)) = q11EdgeS005G017082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P03AtanDown ^ 2) 0 q11EdgeS005G017082P03AtanP0 q11EdgeS005G017082P03AtanP1 q11EdgeS005G017082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a7a0f869981791e9 : q11EdgeS005G017082P03AtanP2 = N3.frac (35181390475228243806523179670543747277309361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P03AtanP2_exact : (q11EdgeS005G017082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G017082P03AtanP2 = N3.frac (35181390475228243806523179670543747277309361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7a0f869981791e9
  have hBridge2 : q11EdgeS005G017082P03AtanP1 = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_53ef59d75410be9c
  have hBridge3 : q11EdgeS005G017082P03AtanDown = N3.frac (77015519637) (1099511627776) := by simp only [q11EdgeS005G017082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77015519637 : Int) * (77015519637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5931390264957132611769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P03AtanDown ^ 2) = (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) := pow_two q11EdgeS005G017082P03AtanDown
  have hBridge10 : (q11EdgeS005G017082P03AtanDown ^ 2) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5931390264957132611769 : Int) * (5931390264957132611769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (35181390475228243806523179670543747277309361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P03AtanP1 * (q11EdgeS005G017082P03AtanDown ^ 2)) = N3.frac (35181390475228243806523179670543747277309361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35181390475228243806523179670543747277309361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (35181390475228243806523179670543747277309361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P03AtanP1 * (q11EdgeS005G017082P03AtanDown ^ 2)) = q11EdgeS005G017082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P03AtanDown ^ 2) 1 q11EdgeS005G017082P03AtanP1 q11EdgeS005G017082P03AtanP2 q11EdgeS005G017082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_44789f78ee838645 : q11EdgeS005G017082P03AtanP3 = N3.frac (208674556972424394643050116679118539464015233739364695404922469609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P03AtanP3_exact : (q11EdgeS005G017082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G017082P03AtanP3 = N3.frac (208674556972424394643050116679118539464015233739364695404922469609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44789f78ee838645
  have hBridge2 : q11EdgeS005G017082P03AtanP2 = N3.frac (35181390475228243806523179670543747277309361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a7a0f869981791e9
  have hBridge3 : q11EdgeS005G017082P03AtanDown = N3.frac (77015519637) (1099511627776) := by simp only [q11EdgeS005G017082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77015519637 : Int) * (77015519637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5931390264957132611769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P03AtanDown ^ 2) = (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) := pow_two q11EdgeS005G017082P03AtanDown
  have hBridge10 : (q11EdgeS005G017082P03AtanDown ^ 2) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35181390475228243806523179670543747277309361 : Int) * (5931390264957132611769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (208674556972424394643050116679118539464015233739364695404922469609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P03AtanP2 * (q11EdgeS005G017082P03AtanDown ^ 2)) = N3.frac (208674556972424394643050116679118539464015233739364695404922469609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208674556972424394643050116679118539464015233739364695404922469609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (208674556972424394643050116679118539464015233739364695404922469609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P03AtanP2 * (q11EdgeS005G017082P03AtanDown ^ 2)) = q11EdgeS005G017082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P03AtanDown ^ 2) 2 q11EdgeS005G017082P03AtanP2 q11EdgeS005G017082P03AtanP3 q11EdgeS005G017082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_98d4c9b48c49c508 : q11EdgeS005G017082P03AtanP4 = N3.frac (1237730235770480594586636767491179047740204652331293665930643813053363083131815698228321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P03AtanP4_exact : (q11EdgeS005G017082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G017082P03AtanP4 = N3.frac (1237730235770480594586636767491179047740204652331293665930643813053363083131815698228321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98d4c9b48c49c508
  have hBridge2 : q11EdgeS005G017082P03AtanP3 = N3.frac (208674556972424394643050116679118539464015233739364695404922469609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_44789f78ee838645
  have hBridge3 : q11EdgeS005G017082P03AtanDown = N3.frac (77015519637) (1099511627776) := by simp only [q11EdgeS005G017082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77015519637 : Int) * (77015519637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5931390264957132611769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P03AtanDown ^ 2) = (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) := pow_two q11EdgeS005G017082P03AtanDown
  have hBridge10 : (q11EdgeS005G017082P03AtanDown ^ 2) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208674556972424394643050116679118539464015233739364695404922469609 : Int) * (5931390264957132611769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1237730235770480594586636767491179047740204652331293665930643813053363083131815698228321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P03AtanP3 * (q11EdgeS005G017082P03AtanDown ^ 2)) = N3.frac (1237730235770480594586636767491179047740204652331293665930643813053363083131815698228321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1237730235770480594586636767491179047740204652331293665930643813053363083131815698228321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1237730235770480594586636767491179047740204652331293665930643813053363083131815698228321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P03AtanP3 * (q11EdgeS005G017082P03AtanDown ^ 2)) = q11EdgeS005G017082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P03AtanDown ^ 2) 3 q11EdgeS005G017082P03AtanP3 q11EdgeS005G017082P03AtanP4 q11EdgeS005G017082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_88c63c8fb82d2add : q11EdgeS005G017082P03AtanP5 = N3.frac (7341461071092125110560568666730650801861596871838132568898304933119277590544500643440826255811171224813709849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P03AtanP5_exact : (q11EdgeS005G017082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G017082P03AtanP5 = N3.frac (7341461071092125110560568666730650801861596871838132568898304933119277590544500643440826255811171224813709849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_88c63c8fb82d2add
  have hBridge2 : q11EdgeS005G017082P03AtanP4 = N3.frac (1237730235770480594586636767491179047740204652331293665930643813053363083131815698228321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_98d4c9b48c49c508
  have hBridge3 : q11EdgeS005G017082P03AtanDown = N3.frac (77015519637) (1099511627776) := by simp only [q11EdgeS005G017082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77015519637 : Int) * (77015519637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5931390264957132611769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P03AtanDown ^ 2) = (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) := pow_two q11EdgeS005G017082P03AtanDown
  have hBridge10 : (q11EdgeS005G017082P03AtanDown ^ 2) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1237730235770480594586636767491179047740204652331293665930643813053363083131815698228321 : Int) * (5931390264957132611769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7341461071092125110560568666730650801861596871838132568898304933119277590544500643440826255811171224813709849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P03AtanP4 * (q11EdgeS005G017082P03AtanDown ^ 2)) = N3.frac (7341461071092125110560568666730650801861596871838132568898304933119277590544500643440826255811171224813709849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7341461071092125110560568666730650801861596871838132568898304933119277590544500643440826255811171224813709849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7341461071092125110560568666730650801861596871838132568898304933119277590544500643440826255811171224813709849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P03AtanP4 * (q11EdgeS005G017082P03AtanDown ^ 2)) = q11EdgeS005G017082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P03AtanDown ^ 2) 4 q11EdgeS005G017082P03AtanP4 q11EdgeS005G017082P03AtanP5 q11EdgeS005G017082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a802cd64f3251e5a : q11EdgeS005G017082P03AtanP6 = N3.frac (43545070727637594537023726464428987848199442701544459644308147275884150190862460603487023593510373478324889440172314904251528612881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P03AtanP6_exact : (q11EdgeS005G017082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G017082P03AtanP6 = N3.frac (43545070727637594537023726464428987848199442701544459644308147275884150190862460603487023593510373478324889440172314904251528612881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a802cd64f3251e5a
  have hBridge2 : q11EdgeS005G017082P03AtanP5 = N3.frac (7341461071092125110560568666730650801861596871838132568898304933119277590544500643440826255811171224813709849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_88c63c8fb82d2add
  have hBridge3 : q11EdgeS005G017082P03AtanDown = N3.frac (77015519637) (1099511627776) := by simp only [q11EdgeS005G017082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77015519637 : Int) * (77015519637 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5931390264957132611769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G017082P03AtanDown ^ 2) = (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanDown) := pow_two q11EdgeS005G017082P03AtanDown
  have hBridge10 : (q11EdgeS005G017082P03AtanDown ^ 2) = N3.frac (5931390264957132611769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7341461071092125110560568666730650801861596871838132568898304933119277590544500643440826255811171224813709849 : Int) * (5931390264957132611769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (43545070727637594537023726464428987848199442701544459644308147275884150190862460603487023593510373478324889440172314904251528612881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G017082P03AtanP5 * (q11EdgeS005G017082P03AtanDown ^ 2)) = N3.frac (43545070727637594537023726464428987848199442701544459644308147275884150190862460603487023593510373478324889440172314904251528612881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43545070727637594537023726464428987848199442701544459644308147275884150190862460603487023593510373478324889440172314904251528612881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (43545070727637594537023726464428987848199442701544459644308147275884150190862460603487023593510373478324889440172314904251528612881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082P03AtanP5 * (q11EdgeS005G017082P03AtanDown ^ 2)) = q11EdgeS005G017082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082P03AtanDown ^ 2) 5 q11EdgeS005G017082P03AtanP5 q11EdgeS005G017082P03AtanP6 q11EdgeS005G017082P03AtanP5_exact hBridge19
def q11EdgeS005G017082P03AtanSeries : QI := ⟨((171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421 : Rat) / (715 * 2 ^ 520)), ((171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS005G017082P03AtanShifted : QI := ⟨((171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421 : Rat) / (715 * 2 ^ 520)), ((171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS005G017082P03AtanPositive : QI := ⟨((171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421 : Rat) / (715 * 2 ^ 520)), ((171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS005G017082P03AtanValue : QI := ⟨((-9611241823 : Rat) / 137438953472), ((-38444967291 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e56470c81411e811 : q11EdgeS005G017082P03AtanSeries.lo = N3.frac (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6225148ff27c2d3d : q11EdgeS005G017082P03AtanSeries.hi = N3.frac (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P03AtanSeries_exact : atser q11EdgeS005G017082P03AtanRatio = q11EdgeS005G017082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G017082P03AtanRatio q11EdgeS005G017082P03AtanDown q11EdgeS005G017082P03AtanUp q11EdgeS005G017082P03AtanH0 q11EdgeS005G017082P03AtanP6 q11EdgeS005G017082P03AtanSeries
    q11EdgeS005G017082P03AtanDown_exact q11EdgeS005G017082P03AtanUp_exact q11EdgeS005G017082P03AtanH0_exact q11EdgeS005G017082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P03AtanDown = N3.frac (77015519637) (1099511627776) := by simp only [q11EdgeS005G017082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G017082P03AtanUp = N3.frac (38507759819) (549755813888) := by simp only [q11EdgeS005G017082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G017082P03AtanH0 = N3.frac (141792152836097759795221805470862089769339452067973549452016611528039456670082305985081818410788916158847245973613250162051) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_138ee6ecf9a8573c
  have hBridge7 : q11EdgeS005G017082P03AtanP6 = N3.frac (43545070727637594537023726464428987848199442701544459644308147275884150190862460603487023593510373478324889440172314904251528612881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a802cd64f3251e5a
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (77015519637 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G017082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (77015519637 : Int) * (141792152836097759795221805470862089769339452067973549452016611528039456670082305985081818410788916158847245973613250162051 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (10920196331120992261960614058011773305949419371259837156618375934387923351285534467000311414867781905093646683564180451698832222695487 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanH0) = N3.frac (10920196331120992261960614058011773305949419371259837156618375934387923351285534467000311414867781905093646683564180451698832222695487) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (77015519637 : Int) * (43545070727637594537023726464428987848199442701544459644308147275884150190862460603487023593510373478324889440172314904251528612881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3353646249718927040685594729056147295615038554473253661964768151804943825561425132573993736240680474383134516545444855172131376672604026644197 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanP6) = N3.frac (3353646249718927040685594729056147295615038554473253661964768151804943825561425132573993736240680474383134516545444855172131376672604026644197) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3353646249718927040685594729056147295615038554473253661964768151804943825561425132573993736240680474383134516545444855172131376672604026644197 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3353646249718927040685594729056147295615038554473253661964768151804943825561425132573993736240680474383134516545444855172131376672604026644197 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanP6) / (13 : Rat)) = N3.frac (3353646249718927040685594729056147295615038554473253661964768151804943825561425132573993736240680474383134516545444855172131376672604026644197) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((10920196331120992261960614058011773305949419371259837156618375934387923351285534467000311414867781905093646683564180451698832222695487 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3353646249718927040685594729056147295615038554473253661964768151804943825561425132573993736240680474383134516545444855172131376672604026644197 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanH0) - ((q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanP6) / (13 : Rat))) = N3.frac (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((10920196331120992261960614058011773305949419371259837156618375934387923351285534467000311414867781905093646683564180451698832222695487 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3353646249718927040685594729056147295615038554473253661964768151804943825561425132573993736240680474383134516545444855172131376672604026644197 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (171622194899390640671669892107323834647375427836212205100459227112292365947279567225371903860083846037536599717735907772555753336175395511215021029636766391091 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanH0) + ((q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanP6) / (13 : Rat))) = N3.frac (171622194899390640671669892107323834647375427836212205100459227112292365947279567225371903860083846037536599717735907772555753336175395511215021029636766391091) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((38507759819 : Int) * 1099511627776 - (77015519637 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G017082P03AtanUp - q11EdgeS005G017082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((171622194899390640671669892107323834647375427836212205100459227112292365947279567225371903860083846037536599717735907772555753336175395511215021029636766391091 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanH0) + ((q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P03AtanUp - q11EdgeS005G017082P03AtanDown)) = N3.frac (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G017082P03AtanSeries.lo = N3.frac (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e56470c81411e811
  have hBridge52 : q11EdgeS005G017082P03AtanSeries.hi = N3.frac (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6225148ff27c2d3d
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanH0) - ((q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanP6) / (13 : Rat))) = q11EdgeS005G017082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanH0) + ((q11EdgeS005G017082P03AtanDown * q11EdgeS005G017082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G017082P03AtanUp - q11EdgeS005G017082P03AtanDown)) = q11EdgeS005G017082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7523c0e8a561df89 : q11EdgeS005G017082P03AtanShifted.lo = N3.frac (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3a0ce76614bfdf9 : q11EdgeS005G017082P03AtanShifted.hi = N3.frac (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P03AtanShifted_exact : atanS q11EdgeS005G017082P03AtanReduced = q11EdgeS005G017082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G017082P03AtanReduced q11EdgeS005G017082P03AtanRatio q11EdgeS005G017082P03AtanIndex q11EdgeS005G017082P03AtanSeries q11EdgeS005G017082P03AtanShifted
    q11EdgeS005G017082P03AtanIndex_exact q11EdgeS005G017082P03AtanRatio_exact q11EdgeS005G017082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P03AtanSeries.lo = N3.frac (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e56470c81411e811
  have hBridge5 : q11EdgeS005G017082P03AtanSeries.hi = N3.frac (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6225148ff27c2d3d
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G017082P03AtanSeries.lo) = N3.frac (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G017082P03AtanSeries.hi) = N3.frac (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G017082P03AtanShifted.lo = N3.frac (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7523c0e8a561df89
  have hBridge17 : q11EdgeS005G017082P03AtanShifted.hi = N3.frac (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3a0ce76614bfdf9
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G017082P03AtanSeries.lo) = q11EdgeS005G017082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G017082P03AtanSeries.hi) = q11EdgeS005G017082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G017082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_09386bc863c33887 : q11EdgeS005G017082P03AtanPositive.lo = N3.frac (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3c5aad6c8a4cda7 : q11EdgeS005G017082P03AtanPositive.hi = N3.frac (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082P03AtanPositive_exact : atanP q11EdgeS005G017082P03AtanMagnitude = q11EdgeS005G017082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082P03AtanMagnitude q11EdgeS005G017082P03AtanReduced q11EdgeS005G017082P03AtanShifted q11EdgeS005G017082P03AtanPositive
    q11EdgeS005G017082P03AtanReduced_exact q11EdgeS005G017082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P03AtanMagnitude = N3.frac (81349515771268454361) (1161385898918750000000) := by simp only [q11EdgeS005G017082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1161385898918750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (81349515771268454361 : Int) * 1 ≤ (1 : Int) * 1161385898918750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P03AtanShifted.lo = N3.frac (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7523c0e8a561df89
  have hBridge10 : q11EdgeS005G017082P03AtanShifted.hi = N3.frac (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3a0ce76614bfdf9
  have hBridge11 : q11EdgeS005G017082P03AtanPositive.lo = N3.frac (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09386bc863c33887
  have hBridge12 : q11EdgeS005G017082P03AtanPositive.hi = N3.frac (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3c5aad6c8a4cda7
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt15 : (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G017082P03AtanShifted.lo = q11EdgeS005G017082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G017082P03AtanShifted.hi = q11EdgeS005G017082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G017082P03AtanValue_exact : atanI q11EdgeS005G017082P03AtanArgument = q11EdgeS005G017082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G017082P03AtanArgument q11EdgeS005G017082P03AtanMagnitude q11EdgeS005G017082P03AtanPositive q11EdgeS005G017082P03AtanValue
    q11EdgeS005G017082P03AtanMagnitude_exact q11EdgeS005G017082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P03AtanArgument = N3.frac (-81349515771268454361) (1161385898918750000000) := by simp only [q11EdgeS005G017082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1161385898918750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-81349515771268454361 : Int) * 1 < (0 : Int) * 1161385898918750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G017082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G017082P03AtanPositive.lo = N3.frac (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_09386bc863c33887
  have hBridge10 : q11EdgeS005G017082P03AtanPositive.hi = N3.frac (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3c5aad6c8a4cda7
  have hBridge11 : (-q11EdgeS005G017082P03AtanPositive.hi) = N3.frac (-171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931) (((715 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((715 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (-76889934584 : Int) * ((715 * 2 ^ 520 : Nat) : Int) ≤ (-171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 819294363551116281601116646885952409151572986544298216994358112987696865643977681981676551930394977008642421586852720460710081312802091625141966088817663279104 rfl
  have hInt14 : (-171622194901622690885145826552761676666677541744822452772464681485156663173411708018628036278469864901226996477115184028307559071545640813825712153630763866931 : Int) * 1099511627776 < ((-76889934584 : Int)+1) * ((715 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1634870799945576691504912888785645666022250133256933466864162573671134822420684356652138519606075026395741009735601686287561029397096608537853249025255969652735 rfl
  have hBridge15 : (rdn (-q11EdgeS005G017082P03AtanPositive.hi)) = N3.frac (-76889934584) 1099511627776 := root129_rdn_cert (-76889934584 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G017082P03AtanPositive.lo) = N3.frac (-171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421) (((715 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((715 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt18 : ((-76889934582 : Int)-1) * ((715 * 2 ^ 520 : Nat) : Int) < (-171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 819699974586287748478944490978306117873254086788188544364171514847481750298367283127581538660301891053685300598047206277178800334492119676417593931825649025023 rfl
  have hInt19 : (-171622194899390271770582423025349359231955231660009687446218235054389549822782868681551092103319262898225613242883725627758933337241326576763587043193835529421 : Int) * 1099511627776 ≤ (-76889934582 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1634465188910405224627085044693291957300569033013043139494349171811349937766294755506233532876168112350698130724407200471092310375406580486577621182247983906816 rfl
  have hBridge20 : (rup (-q11EdgeS005G017082P03AtanPositive.lo)) = N3.frac (-76889934582) 1099511627776 := root129_rup_cert (-76889934582 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G017082P03AtanValue.lo = N3.frac (-9611241823) (137438953472) := by simp only [q11EdgeS005G017082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G017082P03AtanValue.hi = N3.frac (-38444967291) (549755813888) := by simp only [q11EdgeS005G017082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-76889934584 : Int) * 137438953472 = (-9611241823 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G017082P03AtanPositive.hi)) = q11EdgeS005G017082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-76889934582 : Int) * 549755813888 = (-38444967291 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G017082P03AtanPositive.lo)) = q11EdgeS005G017082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G017082P03 : EV := ⟨⟨((-458888733 : Rat) / 274877906944), ((-1835554929 : Rat) / 1099511627776)⟩, ⟨((27415499491 : Rat) / 1099511627776), ((6853874873 : Rat) / 274877906944)⟩, ⟨((-9611241823 : Rat) / 137438953472), ((-38444967291 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G017082P03AtU_exact : edge q11EdgeS005G017082P03U q11EdgeS005G017082Y = q11EdgeS005G017082P03 := by
  refine q11Edge082_exact q11EdgeS005G017082P03U q11EdgeS005G017082Y q11EdgeS005G017082P03LogArgument q11EdgeS005G017082P03AtanArgument q11EdgeS005G017082P03LogValue q11EdgeS005G017082P03AtanValue q11EdgeS005G017082P03
    q11EdgeS005G017082P03LogArgument_exact q11EdgeS005G017082P03AtanArgument_exact q11EdgeS005G017082P03LogValue_exact q11EdgeS005G017082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G017082P03U = N3.frac (-81349515771268454361) (1135561165855609461250) := by simp only [q11EdgeS005G017082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1135561165855609461250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-81349515771268454361 : Int) * 1 < (0 : Int) * 1135561165855609461250 := by decide +kernel
  have hBridge19 : q11EdgeS005G017082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 908448932684487569 ≤ (929108719135000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G017082P03LogValue.lo = N3.frac (27415499491) (549755813888) := by simp only [q11EdgeS005G017082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G017082P03LogValue.hi = N3.frac (6853874873) (137438953472) := by simp only [q11EdgeS005G017082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (27415499491 : Int) * (1099511627776 : Int) = (27415499491 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P03LogValue.lo) = N3.frac (27415499491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (6853874873 : Int) * (274877906944 : Int) = (6853874873 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P03LogValue.hi) = N3.frac (6853874873) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G017082P03AtanValue.lo = N3.frac (-9611241823) (137438953472) := by simp only [q11EdgeS005G017082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G017082P03AtanValue.hi = N3.frac (-38444967291) (549755813888) := by simp only [q11EdgeS005G017082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((6853874873 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-268024032071 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P03LogValue.hi) - (1 : Rat)) = N3.frac (-268024032071) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1135561165855609461250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (312140676477278367629883473920000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-81349515771268454361 : Int) * (-268024032071 : Int) * (312140676477278367629883473920000 : Int) = (21803625224038776512003263811631 : Int) * 1135561165855609461250 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P03LogValue.hi) - (1 : Rat))) = N3.frac (21803625224038776512003263811631) (312140676477278367629883473920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1950879227982989797686771712 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (929108719135000000 : Int) * (-9611241823 : Int) * (1950879227982989797686771712 : Int) = (-139529509054129255986015625 : Int) * 908448932684487569 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G017082Y * q11EdgeS005G017082P03AtanValue.lo) = N3.frac (-139529509054129255986015625) (1950879227982989797686771712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (312140676477278367629883473920000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1950879227982989797686771712 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (312140676477278367629883473920000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((21803625224038776512003263811631 : Int) * 1950879227982989797686771712 + (-139529509054129255986015625 : Int) * 312140676477278367629883473920000) * (312140676477278367629883473920000 : Int) = (-521096224621904445759236188369 : Int) * 312140676477278367629883473920000 * 1950879227982989797686771712 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P03AtanValue.lo)) = N3.frac (-521096224621904445759236188369) (312140676477278367629883473920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((27415499491 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1072096128285 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1072096128285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1135561165855609461250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (249712541181822694103906779136000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-81349515771268454361 : Int) * (-1072096128285 : Int) * (249712541181822694103906779136000 : Int) = (17442900179247291112756864740177 : Int) * 1135561165855609461250 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P03LogValue.lo) - (1 : Rat))) = N3.frac (17442900179247291112756864740177) (249712541181822694103906779136000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (929108719135000000 : Int) * (-38444967291 : Int) * (7803516911931959190747086848 : Int) = (-558118036201999700207578125 : Int) * 908448932684487569 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G017082Y * q11EdgeS005G017082P03AtanValue.hi) = N3.frac (-558118036201999700207578125) (7803516911931959190747086848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (249712541181822694103906779136000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (249712541181822694103906779136000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((17442900179247291112756864740177 : Int) * 7803516911931959190747086848 + (-558118036201999700207578125 : Int) * 249712541181822694103906779136000) * (249712541181822694103906779136000 : Int) = (-416876979216699293885635259823 : Int) * 249712541181822694103906779136000 * 7803516911931959190747086848 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P03AtanValue.hi)) = N3.frac (-416876979216699293885635259823) (249712541181822694103906779136000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (312140676477278367629883473920000 : Nat) := by decide +kernel
  have hInt79 : (-1835554932 : Int) * 312140676477278367629883473920000 ≤ (-521096224621904445759236188369 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-521096224621904445759236188369 : Int) * 1099511627776 < ((-1835554932 : Int)+1) * 312140676477278367629883473920000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P03AtanValue.lo))) = N3.frac (-1835554932) 1099511627776 := root129_rdn_cert (-1835554932 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (249712541181822694103906779136000 : Nat) := by decide +kernel
  have hInt83 : ((-1835554929 : Int)-1) * 249712541181822694103906779136000 < (-416876979216699293885635259823 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-416876979216699293885635259823 : Int) * 1099511627776 ≤ (-1835554929 : Int) * 249712541181822694103906779136000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P03AtanValue.hi))) = N3.frac (-1835554929) 1099511627776 := root129_rup_cert (-1835554929 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G017082P03.g.lo = N3.frac (-458888733) (274877906944) := by simp only [q11EdgeS005G017082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-1835554932 : Int) * 274877906944 = (-458888733 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P03AtanValue.lo))) = q11EdgeS005G017082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G017082P03.g.hi = N3.frac (-1835554929) (1099511627776) := by simp only [q11EdgeS005G017082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-1835554929 : Int) * 1099511627776 = (-1835554929 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G017082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G017082Y * q11EdgeS005G017082P03AtanValue.hi))) = q11EdgeS005G017082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G017082P03.l.lo = N3.frac (27415499491) (1099511627776) := by simp only [q11EdgeS005G017082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (27415499491 : Int) * 1099511627776 = (27415499491 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P03LogValue.lo) = q11EdgeS005G017082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G017082P03.l.hi = N3.frac (6853874873) (274877906944) := by simp only [q11EdgeS005G017082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (6853874873 : Int) * 274877906944 = (6853874873 : Int) * 274877906944 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G017082P03LogValue.hi) = q11EdgeS005G017082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G017082P03.a.lo = N3.frac (-9611241823) (137438953472) := by simp only [q11EdgeS005G017082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-9611241823 : Int) * 137438953472 = (-9611241823 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G017082P03AtanValue.lo = q11EdgeS005G017082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G017082P03.a.hi = N3.frac (-38444967291) (549755813888) := by simp only [q11EdgeS005G017082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-38444967291 : Int) * 549755813888 = (-38444967291 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G017082P03AtanValue.hi = q11EdgeS005G017082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G017082P03_exact : edge (q11EdgeS005G017082X - pinnedEdge 3) q11EdgeS005G017082Y = q11EdgeS005G017082P03 := by
  rw [q11EdgeS005G017082P03U_exact]
  exact q11EdgeS005G017082P03AtU_exact

end Li2Lean.P0.Q11Data
end
