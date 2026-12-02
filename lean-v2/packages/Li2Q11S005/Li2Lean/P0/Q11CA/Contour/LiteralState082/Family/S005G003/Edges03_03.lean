/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G003.Coordinates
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

def q11EdgeS005G003082P03U : Rat := ((1606054300234773758631 : Rat) / 2050691047168764501250)
def q11EdgeS005G003082P03LogArgument : Rat := ((7828040315874756210464484294341727046994161 : Rat) / 4205333770938123912558072074382161251562500)
def q11EdgeS005G003082P03AtanArgument : Rat := ((1606054300234773758631 : Rat) / 2290988847762500000000)
theorem q11EdgeS005G003082P03U_exact : q11EdgeS005G003082X - pinnedEdge 3 = q11EdgeS005G003082P03U := by
  have hBridge1 : q11EdgeS005G003082X = N3.frac (11550944818861006287649) (8202764188675058005000) := by simp only [q11EdgeS005G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8202764188675058005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2050691047168764501250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11550944818861006287649 : Int) * 32 - (20 : Int) * 8202764188675058005000) * (2050691047168764501250 : Int) = (1606054300234773758631 : Int) * 8202764188675058005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082X - pinnedEdge 3) = N3.frac (1606054300234773758631) (2050691047168764501250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G003082P03U = N3.frac (1606054300234773758631) (2050691047168764501250) := by simp only [q11EdgeS005G003082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2050691047168764501250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2050691047168764501250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1606054300234773758631 : Int) * 2050691047168764501250 = (1606054300234773758631 : Int) * 2050691047168764501250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G003082X - pinnedEdge 3) = q11EdgeS005G003082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G003082P03LogArgument_exact : q11EdgeS005G003082P03U ^ 2 + q11EdgeS005G003082Y ^ 2 = q11EdgeS005G003082P03LogArgument := by
  have hBridge1 : q11EdgeS005G003082P03U = N3.frac (1606054300234773758631) (2050691047168764501250) := by simp only [q11EdgeS005G003082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2050691047168764501250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2050691047168764501250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4205333770938123912558072074382161251562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1606054300234773758631 : Int) * (1606054300234773758631 : Int) * (4205333770938123912558072074382161251562500 : Int) = (2579410415302608809208078044341727046994161 : Int) * 2050691047168764501250 * 2050691047168764501250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P03U * q11EdgeS005G003082P03U) = N3.frac (2579410415302608809208078044341727046994161) (4205333770938123912558072074382161251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P03U ^ 2) = (q11EdgeS005G003082P03U * q11EdgeS005G003082P03U) := pow_two q11EdgeS005G003082P03U
  have hBridge8 : (q11EdgeS005G003082P03U ^ 2) = N3.frac (2579410415302608809208078044341727046994161) (4205333770938123912558072074382161251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2691413613400399304037166127604583201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1832791078210000000 : Int) * (1832791078210000000 : Int) * (2691413613400399304037166127604583201 : Int) = (3359123136366174336804100000000000000 : Int) * 1640552837735011601 * 1640552837735011601 := by decide +kernel
  have hBridge14 : (q11EdgeS005G003082Y * q11EdgeS005G003082Y) = N3.frac (3359123136366174336804100000000000000) (2691413613400399304037166127604583201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G003082Y ^ 2) = (q11EdgeS005G003082Y * q11EdgeS005G003082Y) := pow_two q11EdgeS005G003082Y
  have hBridge16 : (q11EdgeS005G003082Y ^ 2) = N3.frac (3359123136366174336804100000000000000) (2691413613400399304037166127604583201) := hBridge15.trans hBridge14
  have hInt17 : (4205333770938123912558072074382161251562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2691413613400399304037166127604583201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4205333770938123912558072074382161251562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2579410415302608809208078044341727046994161 : Int) * 2691413613400399304037166127604583201 + (3359123136366174336804100000000000000 : Int) * 4205333770938123912558072074382161251562500) * (4205333770938123912558072074382161251562500 : Int) = (7828040315874756210464484294341727046994161 : Int) * 4205333770938123912558072074382161251562500 * 2691413613400399304037166127604583201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G003082P03U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = N3.frac (7828040315874756210464484294341727046994161) (4205333770938123912558072074382161251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G003082P03LogArgument = N3.frac (7828040315874756210464484294341727046994161) (4205333770938123912558072074382161251562500) := by simp only [q11EdgeS005G003082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (4205333770938123912558072074382161251562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4205333770938123912558072074382161251562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (7828040315874756210464484294341727046994161 : Int) * 4205333770938123912558072074382161251562500 = (7828040315874756210464484294341727046994161 : Int) * 4205333770938123912558072074382161251562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G003082P03U ^ 2) + (q11EdgeS005G003082Y ^ 2)) = q11EdgeS005G003082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G003082P03AtanArgument_exact : q11EdgeS005G003082P03U / q11EdgeS005G003082Y = q11EdgeS005G003082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G003082P03U = N3.frac (1606054300234773758631) (2050691047168764501250) := by simp only [q11EdgeS005G003082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2050691047168764501250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2290988847762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1832791078210000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1606054300234773758631 : Int) * 1640552837735011601 * (2290988847762500000000 : Int) = (1606054300234773758631 : Int) * 2050691047168764501250 * (1832791078210000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P03U / q11EdgeS005G003082Y) = N3.frac (1606054300234773758631) (2290988847762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G003082P03AtanArgument = N3.frac (1606054300234773758631) (2290988847762500000000) := by simp only [q11EdgeS005G003082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2290988847762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2290988847762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1606054300234773758631 : Int) * 2290988847762500000000 = (1606054300234773758631 : Int) * 2290988847762500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P03U / q11EdgeS005G003082Y) = q11EdgeS005G003082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G003082P03LogK : Int := 1
def q11EdgeS005G003082P03LogDown : Rat := ((127918225681 : Rat) / 137438953472)
def q11EdgeS005G003082P03LogUp : Rat := ((1023345805449 : Rat) / 1099511627776)
def q11EdgeS005G003082P03LogY : Rat := ((-9520727791 : Rat) / 265357179153)
theorem q11EdgeS005G003082P03LogK_exact : logRed q11EdgeS005G003082P03LogArgument = q11EdgeS005G003082P03LogK := by
  have hBridge1 : q11EdgeS005G003082P03LogArgument = N3.frac (7828040315874756210464484294341727046994161) (4205333770938123912558072074382161251562500) := by simp only [q11EdgeS005G003082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (4205333770938123912558072074382161251562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (1265924162076952735370127529862119962950441 : Int) * 7828040315874756210464484294341727046994161 + (-2356461084269109672932185259596867048247398 : Int) * 4205333770938123912558072074382161251562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G003082P03LogArgument.num = (7828040315874756210464484294341727046994161 : Int) ∧ q11EdgeS005G003082P03LogArgument.den = (4205333770938123912558072074382161251562500 : Nat) := N3.canonical hInt2 (1265924162076952735370127529862119962950441) (-2356461084269109672932185259596867048247398) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7828040315874756210464484294341727046994161 := by decide +kernel
  have hInt6 : (7828040315874756210464484294341727046994161 : Nat) < 2 ^ (142 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 7828040315874756210464484294341727046994161 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 4205333770938123912558072074382161251562500 := by decide +kernel
  have hInt9 : (4205333770938123912558072074382161251562500 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 4205333770938123912558072074382161251562500 = 141 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (4205333770938123912558072074382161251562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8410667541876247825116144148764322503125000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7828040315874756210464484294341727046994161 : Int) * 1 * (8410667541876247825116144148764322503125000 : Int) = (7828040315874756210464484294341727046994161 : Int) * 4205333770938123912558072074382161251562500 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P03LogArgument / pow2z (1 : Int)) = N3.frac (7828040315874756210464484294341727046994161) (8410667541876247825116144148764322503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8410667541876247825116144148764322503125000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (7828040315874756210464484294341727046994161 : Int) * 3 ≤ (4 : Int) * 8410667541876247825116144148764322503125000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G003082P03LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (8410667541876247825116144148764322503125000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 8410667541876247825116144148764322503125000 ≤ (7828040315874756210464484294341727046994161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G003082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 141 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G003082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G003082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7828040315874756210464484294341727046994161 : Int) - (Nat.log2 4205333770938123912558072074382161251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G003082P03LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G003082P03LogDown_exact : rdn (q11EdgeS005G003082P03LogArgument / pow2z q11EdgeS005G003082P03LogK) = q11EdgeS005G003082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G003082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P03LogArgument = N3.frac (7828040315874756210464484294341727046994161) (4205333770938123912558072074382161251562500) := by simp only [q11EdgeS005G003082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4205333770938123912558072074382161251562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8410667541876247825116144148764322503125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7828040315874756210464484294341727046994161 : Int) * 1 * (8410667541876247825116144148764322503125000 : Int) = (7828040315874756210464484294341727046994161 : Int) * 4205333770938123912558072074382161251562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P03LogArgument / pow2z q11EdgeS005G003082P03LogK) = N3.frac (7828040315874756210464484294341727046994161) (8410667541876247825116144148764322503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8410667541876247825116144148764322503125000 : Nat) := by decide +kernel
  have hInt17 : (1023345805448 : Int) * 8410667541876247825116144148764322503125000 ≤ (7828040315874756210464484294341727046994161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (7828040315874756210464484294341727046994161 : Int) * 1099511627776 < ((1023345805448 : Int)+1) * 8410667541876247825116144148764322503125000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G003082P03LogArgument / pow2z q11EdgeS005G003082P03LogK)) = N3.frac (1023345805448) 1099511627776 := root129_rdn_cert (1023345805448 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P03LogDown = N3.frac (127918225681) (137438953472) := by simp only [q11EdgeS005G003082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1023345805448 : Int) * 137438953472 = (127918225681 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G003082P03LogArgument / pow2z q11EdgeS005G003082P03LogK)) = q11EdgeS005G003082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P03LogUp_exact : rup (q11EdgeS005G003082P03LogArgument / pow2z q11EdgeS005G003082P03LogK) = q11EdgeS005G003082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G003082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G003082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G003082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P03LogArgument = N3.frac (7828040315874756210464484294341727046994161) (4205333770938123912558072074382161251562500) := by simp only [q11EdgeS005G003082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4205333770938123912558072074382161251562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8410667541876247825116144148764322503125000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7828040315874756210464484294341727046994161 : Int) * 1 * (8410667541876247825116144148764322503125000 : Int) = (7828040315874756210464484294341727046994161 : Int) * 4205333770938123912558072074382161251562500 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P03LogArgument / pow2z q11EdgeS005G003082P03LogK) = N3.frac (7828040315874756210464484294341727046994161) (8410667541876247825116144148764322503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (8410667541876247825116144148764322503125000 : Nat) := by decide +kernel
  have hInt17 : ((1023345805449 : Int)-1) * 8410667541876247825116144148764322503125000 < (7828040315874756210464484294341727046994161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (7828040315874756210464484294341727046994161 : Int) * 1099511627776 ≤ (1023345805449 : Int) * 8410667541876247825116144148764322503125000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G003082P03LogArgument / pow2z q11EdgeS005G003082P03LogK)) = N3.frac (1023345805449) 1099511627776 := root129_rup_cert (1023345805449 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G003082P03LogUp = N3.frac (1023345805449) (1099511627776) := by simp only [q11EdgeS005G003082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1023345805449 : Int) * 1099511627776 = (1023345805449 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G003082P03LogArgument / pow2z q11EdgeS005G003082P03LogK)) = q11EdgeS005G003082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G003082P03LogY_exact : logCoordinate q11EdgeS005G003082P03LogDown = q11EdgeS005G003082P03LogY := by
  have hBridge1 : q11EdgeS005G003082P03LogDown = N3.frac (127918225681) (137438953472) := by simp only [q11EdgeS005G003082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((127918225681 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-9520727791 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G003082P03LogDown - (1 : Rat)) = N3.frac (-9520727791) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((127918225681 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (265357179153 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G003082P03LogDown + (1 : Rat)) = N3.frac (265357179153) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-9520727791 : Int) * 137438953472 * (265357179153 : Int) = (-9520727791 : Int) * 137438953472 * (265357179153 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G003082P03LogDown - (1 : Rat)) / (q11EdgeS005G003082P03LogDown + (1 : Rat))) = N3.frac (-9520727791) (265357179153) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G003082P03LogDown = ((q11EdgeS005G003082P03LogDown - (1 : Rat)) / (q11EdgeS005G003082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G003082P03LogDown = N3.frac (-9520727791) (265357179153) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G003082P03LogY = N3.frac (-9520727791) (265357179153) := by simp only [q11EdgeS005G003082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-9520727791 : Int) * 265357179153 = (-9520727791 : Int) * 265357179153 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G003082P03LogDown = q11EdgeS005G003082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G003082P03LogH0 : Rat := ((666738612644841614141995215975563855171525774332654553508622786224397739498912761012379043677363933412646846573022348 : Rat) / 666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865)
def q11EdgeS005G003082P03LogH1 : Rat := ((3157343462040333255730882666389172496253857905273312712361871342068030092524340616004755071243 : Rat) / 9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985)
def q11EdgeS005G003082P03LogH2 : Rat := ((26907622443342094134697946381877219965233375785960700251646016114419808 : Rat) / 134414394633745404998302444879957018608865758209973405685215639946237665)
def q11EdgeS005G003082P03LogH3 : Rat := ((54594780141522569875382659921969590228852792055 : Rat) / 381780807734905248702093732559428490375587722637)
def q11EdgeS005G003082P03LogH4 : Rat := ((86152728458604843714292 : Rat) / 774558757808410715771499)
def q11EdgeS005G003082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P03LogP1 : Rat := ((90644257670319739681 : Rat) / 70414432528037337797409)
def q11EdgeS005G003082P03LogP2 : Rat := ((8216381448603318960963877440003605981761 : Rat) / 4958192308245522710416801721551019355527113281)
def q11EdgeS005G003082P03LogP3 : Rat := ((744767797144834208698157121334106667965087253972327953958241 : Rat) / 349128297749988064930655700986901347036014956389541313468092571288929)
def q11EdgeS005G003082P03LogP4 : Rat := ((67508924108952774140544471361041255153555749173535556026056971746784460664661121 : Rat) / 24583670965545064492516076940841256672856767736548519231135868705531028467494955921006584961)
def q11EdgeS005G003082P03LogP5 : Rat := ((6119296311977975694916075625391921870078415711546484006589091653441369730273664991383723864801642401 : Rat) / 1731045240494843456577762897743404720227095228113043082382148879862232395945551155498735012985941940284628764166049)
def q11EdgeS005G003082P03LogP6 : Rat := ((554679071663968918105706382440949980070130865461511686560390862458724258132015595204005353532254216852565229939571814081 : Rat) / 121890568289804321321612593496225604928957893806106374487254803256670414551758164913668404423288670190968041314229665343435077976397967041)
theorem q11EdgeS005G003082P03LogH6_exact : hsum (q11EdgeS005G003082P03LogY ^ 2) 6 0 = q11EdgeS005G003082P03LogH6 := by
  have hBridge1 : q11EdgeS005G003082P03LogY = N3.frac (-9520727791) (265357179153) := by simp only [q11EdgeS005G003082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9520727791 : Int) * (-9520727791 : Int) * (70414432528037337797409 : Int) = (90644257670319739681 : Int) * 265357179153 * 265357179153 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) = N3.frac (90644257670319739681) (70414432528037337797409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P03LogY ^ 2) = (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) := pow_two q11EdgeS005G003082P03LogY
  have hBridge8 : (q11EdgeS005G003082P03LogY ^ 2) = N3.frac (90644257670319739681) (70414432528037337797409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G003082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G003082P03LogH5_exact : hsum (q11EdgeS005G003082P03LogY ^ 2) 5 1 = q11EdgeS005G003082P03LogH5 := by
  have hBridge1 : q11EdgeS005G003082P03LogY = N3.frac (-9520727791) (265357179153) := by simp only [q11EdgeS005G003082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9520727791 : Int) * (-9520727791 : Int) * (70414432528037337797409 : Int) = (90644257670319739681 : Int) * 265357179153 * 265357179153 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) = N3.frac (90644257670319739681) (70414432528037337797409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P03LogY ^ 2) = (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) := pow_two q11EdgeS005G003082P03LogY
  have hBridge8 : (q11EdgeS005G003082P03LogY ^ 2) = N3.frac (90644257670319739681) (70414432528037337797409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (90644257670319739681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 70414432528037337797409 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH6)) = q11EdgeS005G003082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P03LogY ^ 2) 5 0 q11EdgeS005G003082P03LogH6 q11EdgeS005G003082P03LogH5 q11EdgeS005G003082P03LogH6_exact hBridge32
theorem q11EdgeS005G003082P03LogH4_exact : hsum (q11EdgeS005G003082P03LogY ^ 2) 4 2 = q11EdgeS005G003082P03LogH4 := by
  have hBridge1 : q11EdgeS005G003082P03LogY = N3.frac (-9520727791) (265357179153) := by simp only [q11EdgeS005G003082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9520727791 : Int) * (-9520727791 : Int) * (70414432528037337797409 : Int) = (90644257670319739681 : Int) * 265357179153 * 265357179153 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) = N3.frac (90644257670319739681) (70414432528037337797409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P03LogY ^ 2) = (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) := pow_two q11EdgeS005G003082P03LogY
  have hBridge8 : (q11EdgeS005G003082P03LogY ^ 2) = N3.frac (90644257670319739681) (70414432528037337797409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P03LogH4 = N3.frac (86152728458604843714292) (774558757808410715771499) := by simp only [q11EdgeS005G003082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (774558757808410715771499 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (90644257670319739681 : Int) * (1 : Int) * (774558757808410715771499 : Int) = (90644257670319739681 : Int) * 70414432528037337797409 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH5) = N3.frac (90644257670319739681) (774558757808410715771499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (774558757808410715771499 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (774558757808410715771499 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 774558757808410715771499 + (90644257670319739681 : Int) * 9) * (774558757808410715771499 : Int) = (86152728458604843714292 : Int) * 9 * 774558757808410715771499 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH5)) = N3.frac (86152728458604843714292) (774558757808410715771499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (774558757808410715771499 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (774558757808410715771499 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (86152728458604843714292 : Int) * 774558757808410715771499 = (86152728458604843714292 : Int) * 774558757808410715771499 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH5)) = q11EdgeS005G003082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P03LogY ^ 2) 4 1 q11EdgeS005G003082P03LogH5 q11EdgeS005G003082P03LogH4 q11EdgeS005G003082P03LogH5_exact hBridge32
theorem q11EdgeS005G003082P03LogH3_exact : hsum (q11EdgeS005G003082P03LogY ^ 2) 3 3 = q11EdgeS005G003082P03LogH3 := by
  have hBridge1 : q11EdgeS005G003082P03LogY = N3.frac (-9520727791) (265357179153) := by simp only [q11EdgeS005G003082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9520727791 : Int) * (-9520727791 : Int) * (70414432528037337797409 : Int) = (90644257670319739681 : Int) * 265357179153 * 265357179153 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) = N3.frac (90644257670319739681) (70414432528037337797409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P03LogY ^ 2) = (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) := pow_two q11EdgeS005G003082P03LogY
  have hBridge8 : (q11EdgeS005G003082P03LogY ^ 2) = N3.frac (90644257670319739681) (70414432528037337797409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P03LogH3 = N3.frac (54594780141522569875382659921969590228852792055) (381780807734905248702093732559428490375587722637) := by simp only [q11EdgeS005G003082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P03LogH4 = N3.frac (86152728458604843714292) (774558757808410715771499) := by simp only [q11EdgeS005G003082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (774558757808410715771499 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54540115390700749814584818937061212910798246091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (90644257670319739681 : Int) * (86152728458604843714292 : Int) * (54540115390700749814584818937061212910798246091 : Int) = (7809250117402865828262997844053902579220852 : Int) * 70414432528037337797409 * 774558757808410715771499 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH4) = N3.frac (7809250117402865828262997844053902579220852) (54540115390700749814584818937061212910798246091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54540115390700749814584818937061212910798246091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (381780807734905248702093732559428490375587722637 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 54540115390700749814584818937061212910798246091 + (7809250117402865828262997844053902579220852 : Int) * 7) * (381780807734905248702093732559428490375587722637 : Int) = (54594780141522569875382659921969590228852792055 : Int) * 7 * 54540115390700749814584818937061212910798246091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH4)) = N3.frac (54594780141522569875382659921969590228852792055) (381780807734905248702093732559428490375587722637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (381780807734905248702093732559428490375587722637 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (381780807734905248702093732559428490375587722637 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54594780141522569875382659921969590228852792055 : Int) * 381780807734905248702093732559428490375587722637 = (54594780141522569875382659921969590228852792055 : Int) * 381780807734905248702093732559428490375587722637 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH4)) = q11EdgeS005G003082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P03LogY ^ 2) 3 2 q11EdgeS005G003082P03LogH4 q11EdgeS005G003082P03LogH3 q11EdgeS005G003082P03LogH4_exact hBridge32
theorem q11EdgeS005G003082P03LogH2_exact : hsum (q11EdgeS005G003082P03LogY ^ 2) 2 4 = q11EdgeS005G003082P03LogH2 := by
  have hBridge1 : q11EdgeS005G003082P03LogY = N3.frac (-9520727791) (265357179153) := by simp only [q11EdgeS005G003082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9520727791 : Int) * (-9520727791 : Int) * (70414432528037337797409 : Int) = (90644257670319739681 : Int) * 265357179153 * 265357179153 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) = N3.frac (90644257670319739681) (70414432528037337797409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P03LogY ^ 2) = (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) := pow_two q11EdgeS005G003082P03LogY
  have hBridge8 : (q11EdgeS005G003082P03LogY ^ 2) = N3.frac (90644257670319739681) (70414432528037337797409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P03LogH2 = N3.frac (26907622443342094134697946381877219965233375785960700251646016114419808) (134414394633745404998302444879957018608865758209973405685215639946237665) := by simp only [q11EdgeS005G003082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P03LogH3 = N3.frac (54594780141522569875382659921969590228852792055) (381780807734905248702093732559428490375587722637) := by simp only [q11EdgeS005G003082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (381780807734905248702093732559428490375587722637 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (26882878926749080999660488975991403721773151641994681137043127989247533 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (90644257670319739681 : Int) * (54594780141522569875382659921969590228852792055 : Int) * (26882878926749080999660488975991403721773151641994681137043127989247533 : Int) = (4948703318602627007491481177163248692044828793203822920577625034455 : Int) * 70414432528037337797409 * 381780807734905248702093732559428490375587722637 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH3) = N3.frac (4948703318602627007491481177163248692044828793203822920577625034455) (26882878926749080999660488975991403721773151641994681137043127989247533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26882878926749080999660488975991403721773151641994681137043127989247533 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (134414394633745404998302444879957018608865758209973405685215639946237665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 26882878926749080999660488975991403721773151641994681137043127989247533 + (4948703318602627007491481177163248692044828793203822920577625034455 : Int) * 5) * (134414394633745404998302444879957018608865758209973405685215639946237665 : Int) = (26907622443342094134697946381877219965233375785960700251646016114419808 : Int) * 5 * 26882878926749080999660488975991403721773151641994681137043127989247533 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH3)) = N3.frac (26907622443342094134697946381877219965233375785960700251646016114419808) (134414394633745404998302444879957018608865758209973405685215639946237665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134414394633745404998302444879957018608865758209973405685215639946237665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (134414394633745404998302444879957018608865758209973405685215639946237665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (26907622443342094134697946381877219965233375785960700251646016114419808 : Int) * 134414394633745404998302444879957018608865758209973405685215639946237665 = (26907622443342094134697946381877219965233375785960700251646016114419808 : Int) * 134414394633745404998302444879957018608865758209973405685215639946237665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH3)) = q11EdgeS005G003082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P03LogY ^ 2) 2 3 q11EdgeS005G003082P03LogH3 q11EdgeS005G003082P03LogH2 q11EdgeS005G003082P03LogH3_exact hBridge32
theorem q11EdgeS005G003082P03LogH1_exact : hsum (q11EdgeS005G003082P03LogY ^ 2) 1 5 = q11EdgeS005G003082P03LogH1 := by
  have hBridge1 : q11EdgeS005G003082P03LogY = N3.frac (-9520727791) (265357179153) := by simp only [q11EdgeS005G003082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9520727791 : Int) * (-9520727791 : Int) * (70414432528037337797409 : Int) = (90644257670319739681 : Int) * 265357179153 * 265357179153 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) = N3.frac (90644257670319739681) (70414432528037337797409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P03LogY ^ 2) = (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) := pow_two q11EdgeS005G003082P03LogY
  have hBridge8 : (q11EdgeS005G003082P03LogY ^ 2) = N3.frac (90644257670319739681) (70414432528037337797409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P03LogH1 = N3.frac (3157343462040333255730882666389172496253857905273312712361871342068030092524340616004755071243) (9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985) := by simp only [q11EdgeS005G003082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P03LogH2 = N3.frac (26907622443342094134697946381877219965233375785960700251646016114419808) (134414394633745404998302444879957018608865758209973405685215639946237665) := by simp only [q11EdgeS005G003082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (134414394633745404998302444879957018608865758209973405685215639946237665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (90644257670319739681 : Int) * (26907622443342094134697946381877219965233375785960700251646016114419808 : Int) * (9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985 : Int) = (2439021462049979191319458981211223237239379082919411032768191524881439195821272808910001248 : Int) * 70414432528037337797409 * 134414394633745404998302444879957018608865758209973405685215639946237665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH2) = N3.frac (2439021462049979191319458981211223237239379082919411032768191524881439195821272808910001248) (9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985 + (2439021462049979191319458981211223237239379082919411032768191524881439195821272808910001248 : Int) * 3) * (9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985 : Int) = (3157343462040333255730882666389172496253857905273312712361871342068030092524340616004755071243 : Int) * 3 * 9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH2)) = N3.frac (3157343462040333255730882666389172496253857905273312712361871342068030092524340616004755071243) (9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3157343462040333255730882666389172496253857905273312712361871342068030092524340616004755071243 : Int) * 9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985 = (3157343462040333255730882666389172496253857905273312712361871342068030092524340616004755071243 : Int) * 9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH2)) = q11EdgeS005G003082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P03LogY ^ 2) 1 4 q11EdgeS005G003082P03LogH2 q11EdgeS005G003082P03LogH1 q11EdgeS005G003082P03LogH2_exact hBridge32
theorem q11EdgeS005G003082P03LogH0_exact : hsum (q11EdgeS005G003082P03LogY ^ 2) 0 6 = q11EdgeS005G003082P03LogH0 := by
  have hBridge1 : q11EdgeS005G003082P03LogY = N3.frac (-9520727791) (265357179153) := by simp only [q11EdgeS005G003082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-9520727791 : Int) * (-9520727791 : Int) * (70414432528037337797409 : Int) = (90644257670319739681 : Int) * 265357179153 * 265357179153 := by decide +kernel
  have hBridge6 : (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) = N3.frac (90644257670319739681) (70414432528037337797409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P03LogY ^ 2) = (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) := pow_two q11EdgeS005G003082P03LogY
  have hBridge8 : (q11EdgeS005G003082P03LogY ^ 2) = N3.frac (90644257670319739681) (70414432528037337797409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G003082P03LogH0 = N3.frac (666738612644841614141995215975563855171525774332654553508622786224397739498912761012379043677363933412646846573022348) (666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865) := by simp only [q11EdgeS005G003082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G003082P03LogH1 = N3.frac (3157343462040333255730882666389172496253857905273312712361871342068030092524340616004755071243) (9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985) := by simp only [q11EdgeS005G003082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (90644257670319739681 : Int) * (3157343462040333255730882666389172496253857905273312712361871342068030092524340616004755071243 : Int) * (666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865 : Int) = (286195054326883359556500344353037884094111509132966791495467477438267059875566145366063677776286403064772369093483 : Int) * 70414432528037337797409 * 9464713321734849829618689622223883819049855578571179903987309451629445959985558029587535209985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH1) = N3.frac (286195054326883359556500344353037884094111509132966791495467477438267059875566145366063677776286403064772369093483) (666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865 + (286195054326883359556500344353037884094111509132966791495467477438267059875566145366063677776286403064772369093483 : Int) * 1) * (666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865 : Int) = (666738612644841614141995215975563855171525774332654553508622786224397739498912761012379043677363933412646846573022348 : Int) * 1 * 666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH1)) = N3.frac (666738612644841614141995215975563855171525774332654553508622786224397739498912761012379043677363933412646846573022348) (666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (666738612644841614141995215975563855171525774332654553508622786224397739498912761012379043677363933412646846573022348 : Int) * 666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865 = (666738612644841614141995215975563855171525774332654553508622786224397739498912761012379043677363933412646846573022348 : Int) * 666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G003082P03LogY ^ 2) * q11EdgeS005G003082P03LogH1)) = q11EdgeS005G003082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G003082P03LogY ^ 2) 0 5 q11EdgeS005G003082P03LogH1 q11EdgeS005G003082P03LogH0 q11EdgeS005G003082P03LogH1_exact hBridge32
theorem q11EdgeS005G003082P03LogP0_exact : (q11EdgeS005G003082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P03LogP0 := by
  have hBridge1 : q11EdgeS005G003082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G003082P03LogP1_exact : (q11EdgeS005G003082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P03LogP1 := by
  have hBridge1 : q11EdgeS005G003082P03LogP1 = N3.frac (90644257670319739681) (70414432528037337797409) := by simp only [q11EdgeS005G003082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P03LogY = N3.frac (-9520727791) (265357179153) := by simp only [q11EdgeS005G003082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9520727791 : Int) * (-9520727791 : Int) * (70414432528037337797409 : Int) = (90644257670319739681 : Int) * 265357179153 * 265357179153 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) = N3.frac (90644257670319739681) (70414432528037337797409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P03LogY ^ 2) = (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) := pow_two q11EdgeS005G003082P03LogY
  have hBridge10 : (q11EdgeS005G003082P03LogY ^ 2) = N3.frac (90644257670319739681) (70414432528037337797409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (90644257670319739681 : Int) * (70414432528037337797409 : Int) = (90644257670319739681 : Int) * 1 * 70414432528037337797409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P03LogP0 * (q11EdgeS005G003082P03LogY ^ 2)) = N3.frac (90644257670319739681) (70414432528037337797409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (90644257670319739681 : Int) * 70414432528037337797409 = (90644257670319739681 : Int) * 70414432528037337797409 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P03LogP0 * (q11EdgeS005G003082P03LogY ^ 2)) = q11EdgeS005G003082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P03LogY ^ 2) 0 q11EdgeS005G003082P03LogP0 q11EdgeS005G003082P03LogP1 q11EdgeS005G003082P03LogP0_exact hBridge19
theorem q11EdgeS005G003082P03LogP2_exact : (q11EdgeS005G003082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P03LogP2 := by
  have hBridge1 : q11EdgeS005G003082P03LogP2 = N3.frac (8216381448603318960963877440003605981761) (4958192308245522710416801721551019355527113281) := by simp only [q11EdgeS005G003082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P03LogP1 = N3.frac (90644257670319739681) (70414432528037337797409) := by simp only [q11EdgeS005G003082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P03LogY = N3.frac (-9520727791) (265357179153) := by simp only [q11EdgeS005G003082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9520727791 : Int) * (-9520727791 : Int) * (70414432528037337797409 : Int) = (90644257670319739681 : Int) * 265357179153 * 265357179153 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) = N3.frac (90644257670319739681) (70414432528037337797409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P03LogY ^ 2) = (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) := pow_two q11EdgeS005G003082P03LogY
  have hBridge10 : (q11EdgeS005G003082P03LogY ^ 2) = N3.frac (90644257670319739681) (70414432528037337797409) := hBridge9.trans hBridge8
  have hInt11 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4958192308245522710416801721551019355527113281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (90644257670319739681 : Int) * (90644257670319739681 : Int) * (4958192308245522710416801721551019355527113281 : Int) = (8216381448603318960963877440003605981761 : Int) * 70414432528037337797409 * 70414432528037337797409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P03LogP1 * (q11EdgeS005G003082P03LogY ^ 2)) = N3.frac (8216381448603318960963877440003605981761) (4958192308245522710416801721551019355527113281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4958192308245522710416801721551019355527113281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4958192308245522710416801721551019355527113281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8216381448603318960963877440003605981761 : Int) * 4958192308245522710416801721551019355527113281 = (8216381448603318960963877440003605981761 : Int) * 4958192308245522710416801721551019355527113281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P03LogP1 * (q11EdgeS005G003082P03LogY ^ 2)) = q11EdgeS005G003082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P03LogY ^ 2) 1 q11EdgeS005G003082P03LogP1 q11EdgeS005G003082P03LogP2 q11EdgeS005G003082P03LogP1_exact hBridge19
theorem q11EdgeS005G003082P03LogP3_exact : (q11EdgeS005G003082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P03LogP3 := by
  have hBridge1 : q11EdgeS005G003082P03LogP3 = N3.frac (744767797144834208698157121334106667965087253972327953958241) (349128297749988064930655700986901347036014956389541313468092571288929) := by simp only [q11EdgeS005G003082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P03LogP2 = N3.frac (8216381448603318960963877440003605981761) (4958192308245522710416801721551019355527113281) := by simp only [q11EdgeS005G003082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P03LogY = N3.frac (-9520727791) (265357179153) := by simp only [q11EdgeS005G003082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9520727791 : Int) * (-9520727791 : Int) * (70414432528037337797409 : Int) = (90644257670319739681 : Int) * 265357179153 * 265357179153 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) = N3.frac (90644257670319739681) (70414432528037337797409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P03LogY ^ 2) = (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) := pow_two q11EdgeS005G003082P03LogY
  have hBridge10 : (q11EdgeS005G003082P03LogY ^ 2) = N3.frac (90644257670319739681) (70414432528037337797409) := hBridge9.trans hBridge8
  have hInt11 : (4958192308245522710416801721551019355527113281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (349128297749988064930655700986901347036014956389541313468092571288929 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8216381448603318960963877440003605981761 : Int) * (90644257670319739681 : Int) * (349128297749988064930655700986901347036014956389541313468092571288929 : Int) = (744767797144834208698157121334106667965087253972327953958241 : Int) * 4958192308245522710416801721551019355527113281 * 70414432528037337797409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P03LogP2 * (q11EdgeS005G003082P03LogY ^ 2)) = N3.frac (744767797144834208698157121334106667965087253972327953958241) (349128297749988064930655700986901347036014956389541313468092571288929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (349128297749988064930655700986901347036014956389541313468092571288929 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (349128297749988064930655700986901347036014956389541313468092571288929 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (744767797144834208698157121334106667965087253972327953958241 : Int) * 349128297749988064930655700986901347036014956389541313468092571288929 = (744767797144834208698157121334106667965087253972327953958241 : Int) * 349128297749988064930655700986901347036014956389541313468092571288929 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P03LogP2 * (q11EdgeS005G003082P03LogY ^ 2)) = q11EdgeS005G003082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P03LogY ^ 2) 2 q11EdgeS005G003082P03LogP2 q11EdgeS005G003082P03LogP3 q11EdgeS005G003082P03LogP2_exact hBridge19
theorem q11EdgeS005G003082P03LogP4_exact : (q11EdgeS005G003082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P03LogP4 := by
  have hBridge1 : q11EdgeS005G003082P03LogP4 = N3.frac (67508924108952774140544471361041255153555749173535556026056971746784460664661121) (24583670965545064492516076940841256672856767736548519231135868705531028467494955921006584961) := by simp only [q11EdgeS005G003082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P03LogP3 = N3.frac (744767797144834208698157121334106667965087253972327953958241) (349128297749988064930655700986901347036014956389541313468092571288929) := by simp only [q11EdgeS005G003082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P03LogY = N3.frac (-9520727791) (265357179153) := by simp only [q11EdgeS005G003082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9520727791 : Int) * (-9520727791 : Int) * (70414432528037337797409 : Int) = (90644257670319739681 : Int) * 265357179153 * 265357179153 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) = N3.frac (90644257670319739681) (70414432528037337797409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P03LogY ^ 2) = (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) := pow_two q11EdgeS005G003082P03LogY
  have hBridge10 : (q11EdgeS005G003082P03LogY ^ 2) = N3.frac (90644257670319739681) (70414432528037337797409) := hBridge9.trans hBridge8
  have hInt11 : (349128297749988064930655700986901347036014956389541313468092571288929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (24583670965545064492516076940841256672856767736548519231135868705531028467494955921006584961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (744767797144834208698157121334106667965087253972327953958241 : Int) * (90644257670319739681 : Int) * (24583670965545064492516076940841256672856767736548519231135868705531028467494955921006584961 : Int) = (67508924108952774140544471361041255153555749173535556026056971746784460664661121 : Int) * 349128297749988064930655700986901347036014956389541313468092571288929 * 70414432528037337797409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P03LogP3 * (q11EdgeS005G003082P03LogY ^ 2)) = N3.frac (67508924108952774140544471361041255153555749173535556026056971746784460664661121) (24583670965545064492516076940841256672856767736548519231135868705531028467494955921006584961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24583670965545064492516076940841256672856767736548519231135868705531028467494955921006584961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24583670965545064492516076940841256672856767736548519231135868705531028467494955921006584961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (67508924108952774140544471361041255153555749173535556026056971746784460664661121 : Int) * 24583670965545064492516076940841256672856767736548519231135868705531028467494955921006584961 = (67508924108952774140544471361041255153555749173535556026056971746784460664661121 : Int) * 24583670965545064492516076940841256672856767736548519231135868705531028467494955921006584961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P03LogP3 * (q11EdgeS005G003082P03LogY ^ 2)) = q11EdgeS005G003082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P03LogY ^ 2) 3 q11EdgeS005G003082P03LogP3 q11EdgeS005G003082P03LogP4 q11EdgeS005G003082P03LogP3_exact hBridge19
theorem q11EdgeS005G003082P03LogP5_exact : (q11EdgeS005G003082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P03LogP5 := by
  have hBridge1 : q11EdgeS005G003082P03LogP5 = N3.frac (6119296311977975694916075625391921870078415711546484006589091653441369730273664991383723864801642401) (1731045240494843456577762897743404720227095228113043082382148879862232395945551155498735012985941940284628764166049) := by simp only [q11EdgeS005G003082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P03LogP4 = N3.frac (67508924108952774140544471361041255153555749173535556026056971746784460664661121) (24583670965545064492516076940841256672856767736548519231135868705531028467494955921006584961) := by simp only [q11EdgeS005G003082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P03LogY = N3.frac (-9520727791) (265357179153) := by simp only [q11EdgeS005G003082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9520727791 : Int) * (-9520727791 : Int) * (70414432528037337797409 : Int) = (90644257670319739681 : Int) * 265357179153 * 265357179153 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) = N3.frac (90644257670319739681) (70414432528037337797409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P03LogY ^ 2) = (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) := pow_two q11EdgeS005G003082P03LogY
  have hBridge10 : (q11EdgeS005G003082P03LogY ^ 2) = N3.frac (90644257670319739681) (70414432528037337797409) := hBridge9.trans hBridge8
  have hInt11 : (24583670965545064492516076940841256672856767736548519231135868705531028467494955921006584961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1731045240494843456577762897743404720227095228113043082382148879862232395945551155498735012985941940284628764166049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (67508924108952774140544471361041255153555749173535556026056971746784460664661121 : Int) * (90644257670319739681 : Int) * (1731045240494843456577762897743404720227095228113043082382148879862232395945551155498735012985941940284628764166049 : Int) = (6119296311977975694916075625391921870078415711546484006589091653441369730273664991383723864801642401 : Int) * 24583670965545064492516076940841256672856767736548519231135868705531028467494955921006584961 * 70414432528037337797409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P03LogP4 * (q11EdgeS005G003082P03LogY ^ 2)) = N3.frac (6119296311977975694916075625391921870078415711546484006589091653441369730273664991383723864801642401) (1731045240494843456577762897743404720227095228113043082382148879862232395945551155498735012985941940284628764166049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1731045240494843456577762897743404720227095228113043082382148879862232395945551155498735012985941940284628764166049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1731045240494843456577762897743404720227095228113043082382148879862232395945551155498735012985941940284628764166049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6119296311977975694916075625391921870078415711546484006589091653441369730273664991383723864801642401 : Int) * 1731045240494843456577762897743404720227095228113043082382148879862232395945551155498735012985941940284628764166049 = (6119296311977975694916075625391921870078415711546484006589091653441369730273664991383723864801642401 : Int) * 1731045240494843456577762897743404720227095228113043082382148879862232395945551155498735012985941940284628764166049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P03LogP4 * (q11EdgeS005G003082P03LogY ^ 2)) = q11EdgeS005G003082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P03LogY ^ 2) 4 q11EdgeS005G003082P03LogP4 q11EdgeS005G003082P03LogP5 q11EdgeS005G003082P03LogP4_exact hBridge19
theorem q11EdgeS005G003082P03LogP6_exact : (q11EdgeS005G003082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P03LogP6 := by
  have hBridge1 : q11EdgeS005G003082P03LogP6 = N3.frac (554679071663968918105706382440949980070130865461511686560390862458724258132015595204005353532254216852565229939571814081) (121890568289804321321612593496225604928957893806106374487254803256670414551758164913668404423288670190968041314229665343435077976397967041) := by simp only [q11EdgeS005G003082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G003082P03LogP5 = N3.frac (6119296311977975694916075625391921870078415711546484006589091653441369730273664991383723864801642401) (1731045240494843456577762897743404720227095228113043082382148879862232395945551155498735012985941940284628764166049) := by simp only [q11EdgeS005G003082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P03LogY = N3.frac (-9520727791) (265357179153) := by simp only [q11EdgeS005G003082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-9520727791 : Int) * (-9520727791 : Int) * (70414432528037337797409 : Int) = (90644257670319739681 : Int) * 265357179153 * 265357179153 := by decide +kernel
  have hBridge8 : (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) = N3.frac (90644257670319739681) (70414432528037337797409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P03LogY ^ 2) = (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) := pow_two q11EdgeS005G003082P03LogY
  have hBridge10 : (q11EdgeS005G003082P03LogY ^ 2) = N3.frac (90644257670319739681) (70414432528037337797409) := hBridge9.trans hBridge8
  have hInt11 : (1731045240494843456577762897743404720227095228113043082382148879862232395945551155498735012985941940284628764166049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (121890568289804321321612593496225604928957893806106374487254803256670414551758164913668404423288670190968041314229665343435077976397967041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6119296311977975694916075625391921870078415711546484006589091653441369730273664991383723864801642401 : Int) * (90644257670319739681 : Int) * (121890568289804321321612593496225604928957893806106374487254803256670414551758164913668404423288670190968041314229665343435077976397967041 : Int) = (554679071663968918105706382440949980070130865461511686560390862458724258132015595204005353532254216852565229939571814081 : Int) * 1731045240494843456577762897743404720227095228113043082382148879862232395945551155498735012985941940284628764166049 * 70414432528037337797409 := by decide +kernel
  have hBridge15 : (q11EdgeS005G003082P03LogP5 * (q11EdgeS005G003082P03LogY ^ 2)) = N3.frac (554679071663968918105706382440949980070130865461511686560390862458724258132015595204005353532254216852565229939571814081) (121890568289804321321612593496225604928957893806106374487254803256670414551758164913668404423288670190968041314229665343435077976397967041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121890568289804321321612593496225604928957893806106374487254803256670414551758164913668404423288670190968041314229665343435077976397967041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (121890568289804321321612593496225604928957893806106374487254803256670414551758164913668404423288670190968041314229665343435077976397967041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (554679071663968918105706382440949980070130865461511686560390862458724258132015595204005353532254216852565229939571814081 : Int) * 121890568289804321321612593496225604928957893806106374487254803256670414551758164913668404423288670190968041314229665343435077976397967041 = (554679071663968918105706382440949980070130865461511686560390862458724258132015595204005353532254216852565229939571814081 : Int) * 121890568289804321321612593496225604928957893806106374487254803256670414551758164913668404423288670190968041314229665343435077976397967041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G003082P03LogP5 * (q11EdgeS005G003082P03LogY ^ 2)) = q11EdgeS005G003082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P03LogY ^ 2) 5 q11EdgeS005G003082P03LogP5 q11EdgeS005G003082P03LogP6 q11EdgeS005G003082P03LogP5_exact hBridge19
def q11EdgeS005G003082P03LogPositive : QI := ⟨((170797733475 : Rat) / 274877906944), ((341595466951 : Rat) / 549755813888)⟩
theorem q11EdgeS005G003082P03LogPositive_exact : logPos q11EdgeS005G003082P03LogArgument q11EdgeS005G003082P03LogK = q11EdgeS005G003082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G003082P03LogArgument q11EdgeS005G003082P03LogK q11EdgeS005G003082P03LogDown q11EdgeS005G003082P03LogUp q11EdgeS005G003082P03LogY q11EdgeS005G003082P03LogH0 q11EdgeS005G003082P03LogP6 q11EdgeS005G003082P03LogPositive
    q11EdgeS005G003082P03LogDown_exact q11EdgeS005G003082P03LogUp_exact q11EdgeS005G003082P03LogY_exact q11EdgeS005G003082P03LogH0_exact q11EdgeS005G003082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P03LogDown = N3.frac (127918225681) (137438953472) := by simp only [q11EdgeS005G003082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P03LogUp = N3.frac (1023345805449) (1099511627776) := by simp only [q11EdgeS005G003082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P03LogY = N3.frac (-9520727791) (265357179153) := by simp only [q11EdgeS005G003082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G003082P03LogH0 = N3.frac (666738612644841614141995215975563855171525774332654553508622786224397739498912761012379043677363933412646846573022348) (666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865) := by simp only [q11EdgeS005G003082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P03LogP6 = N3.frac (554679071663968918105706382440949980070130865461511686560390862458724258132015595204005353532254216852565229939571814081) (121890568289804321321612593496225604928957893806106374487254803256670414551758164913668404423288670190968041314229665343435077976397967041) := by simp only [q11EdgeS005G003082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 137438953472 < (127918225681 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G003082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (265357179153 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-9520727791 : Int) * 1 < (0 : Int) * 265357179153 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G003082P03LogY) = N3.frac (9520727791) (265357179153) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-9520727791) (265357179153))
  have hInt18 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (176847933571516186009721154129994430321252553247105907508859579054247460202035958789156535343726985113647395172189291686272951345 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-9520727791 : Int) * (666738612644841614141995215975563855171525774332654553508622786224397739498912761012379043677363933412646846573022348 : Int) * (176847933571516186009721154129994430321252553247105907508859579054247460202035958789156535343726985113647395172189291686272951345 : Int) = (-6347836838740527568554992472927597972826644511561698686392241518942475520684877138055098456165081638462860303036286979467673268 : Int) * 265357179153 * 666452417590514730782438715631210817287431662823521586717127318746959472439037194867012979999587647009582074203928865 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogH0) = N3.frac (-6347836838740527568554992472927597972826644511561698686392241518942475520684877138055098456165081638462860303036286979467673268) (176847933571516186009721154129994430321252553247105907508859579054247460202035958789156535343726985113647395172189291686272951345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (176847933571516186009721154129994430321252553247105907508859579054247460202035958789156535343726985113647395172189291686272951345 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (176847933571516186009721154129994430321252553247105907508859579054247460202035958789156535343726985113647395172189291686272951345 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-6347836838740527568554992472927597972826644511561698686392241518942475520684877138055098456165081638462860303036286979467673268 : Int) * (176847933571516186009721154129994430321252553247105907508859579054247460202035958789156535343726985113647395172189291686272951345 : Int) = (-12695673677481055137109984945855195945653289023123397372784483037884951041369754276110196912330163276925720606072573958935346536 : Int) * 1 * 176847933571516186009721154129994430321252553247105907508859579054247460202035958789156535343726985113647395172189291686272951345 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogH0)) = N3.frac (-12695673677481055137109984945855195945653289023123397372784483037884951041369754276110196912330163276925720606072573958935346536) (176847933571516186009721154129994430321252553247105907508859579054247460202035958789156535343726985113647395172189291686272951345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (121890568289804321321612593496225604928957893806106374487254803256670414551758164913668404423288670190968041314229665343435077976397967041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32344537366738586116252730703238900476439279664300518260189781342940059036485669558126825570986269301299837261517546874725137259007560045723626296273 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9520727791 : Int) * (554679071663968918105706382440949980070130865461511686560390862458724258132015595204005353532254216852565229939571814081 : Int) * (32344537366738586116252730703238900476439279664300518260189781342940059036485669558126825570986269301299837261517546874725137259007560045723626296273 : Int) = (5280948452677229491969201830991626891694591059806296355106794484033234634803338624104180083887312737265158334325986620961261825071 : Int) * 265357179153 * 121890568289804321321612593496225604928957893806106374487254803256670414551758164913668404423288670190968041314229665343435077976397967041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G003082P03LogY) * q11EdgeS005G003082P03LogP6) = N3.frac (5280948452677229491969201830991626891694591059806296355106794484033234634803338624104180083887312737265158334325986620961261825071) (32344537366738586116252730703238900476439279664300518260189781342940059036485669558126825570986269301299837261517546874725137259007560045723626296273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (265357179153 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-9520727791 : Int) * (-9520727791 : Int) * (70414432528037337797409 : Int) = (90644257670319739681 : Int) * 265357179153 * 265357179153 := by decide +kernel
  have hBridge37 : (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) = N3.frac (90644257670319739681) (70414432528037337797409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G003082P03LogY ^ 2) = (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogY) := pow_two q11EdgeS005G003082P03LogY
  have hBridge39 : (q11EdgeS005G003082P03LogY ^ 2) = N3.frac (90644257670319739681) (70414432528037337797409) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 70414432528037337797409 - (90644257670319739681 : Int) * 1) * (70414432528037337797409 : Int) = (70323788270367018057728 : Int) * 1 * 70414432528037337797409 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G003082P03LogY ^ 2)) = N3.frac (70323788270367018057728) (70414432528037337797409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (32344537366738586116252730703238900476439279664300518260189781342940059036485669558126825570986269301299837261517546874725137259007560045723626296273 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (70414432528037337797409 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (32302900354636975462125181406626406749887526538156729280758851678917510880753261721576929816792308197628035762262784356438113490311812154991958818816 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (70323788270367018057728 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (5280948452677229491969201830991626891694591059806296355106794484033234634803338624104180083887312737265158334325986620961261825071 : Int) * 70414432528037337797409 * (32302900354636975462125181406626406749887526538156729280758851678917510880753261721576929816792308197628035762262784356438113490311812154991958818816 : Int) = (5280948452677229491969201830991626891694591059806296355106794484033234634803338624104180083887312737265158334325986620961261825071 : Int) * 32344537366738586116252730703238900476439279664300518260189781342940059036485669558126825570986269301299837261517546874725137259007560045723626296273 * (70323788270367018057728 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G003082P03LogY) * q11EdgeS005G003082P03LogP6) / ((1 : Rat) - (q11EdgeS005G003082P03LogY ^ 2))) = N3.frac (5280948452677229491969201830991626891694591059806296355106794484033234634803338624104180083887312737265158334325986620961261825071) (32302900354636975462125181406626406749887526538156729280758851678917510880753261721576929816792308197628035762262784356438113490311812154991958818816) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (32302900354636975462125181406626406749887526538156729280758851678917510880753261721576929816792308197628035762262784356438113490311812154991958818816 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (16151450177318487731062590703313203374943763269078364640379425839458755440376630860788464908396154098814017881131392178219056745155906077495979409408 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (5280948452677229491969201830991626891694591059806296355106794484033234634803338624104180083887312737265158334325986620961261825071 : Int) * (16151450177318487731062590703313203374943763269078364640379425839458755440376630860788464908396154098814017881131392178219056745155906077495979409408 : Int) = (5280948452677229491969201830991626891694591059806296355106794484033234634803338624104180083887312737265158334325986620961261825071 : Int) * 1 * 32302900354636975462125181406626406749887526538156729280758851678917510880753261721576929816792308197628035762262784356438113490311812154991958818816 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G003082P03LogY) * q11EdgeS005G003082P03LogP6) / ((1 : Rat) - (q11EdgeS005G003082P03LogY ^ 2)))) = N3.frac (5280948452677229491969201830991626891694591059806296355106794484033234634803338624104180083887312737265158334325986620961261825071) (16151450177318487731062590703313203374943763269078364640379425839458755440376630860788464908396154098814017881131392178219056745155906077495979409408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G003082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G003082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G003082P03LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G003082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1023345805449 : Int) * 137438953472 - (127918225681 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge71 : (q11EdgeS005G003082P03LogUp - q11EdgeS005G003082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1023345805448 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (127918225681 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 137438953472 * (1023345805448 : Int) = (1 : Int) * 1099511627776 * (127918225681 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082P03LogUp - q11EdgeS005G003082P03LogDown) / q11EdgeS005G003082P03LogDown) = N3.frac (1) (1023345805448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (176847933571516186009721154129994430321252553247105907508859579054247460202035958789156535343726985113647395172189291686272951345 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (16151450177318487731062590703313203374943763269078364640379425839458755440376630860788464908396154098814017881131392178219056745155906077495979409408 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (6218308318267617776459097420775583299353348858595170386546078948191620844545002881403558989732519328043396884235585988614336846885023839835952072622080 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-12695673677481055137109984945855195945653289023123397372784483037884951041369754276110196912330163276925720606072573958935346536 : Int) * 16151450177318487731062590703313203374943763269078364640379425839458755440376630860788464908396154098814017881131392178219056745155906077495979409408 - (5280948452677229491969201830991626891694591059806296355106794484033234634803338624104180083887312737265158334325986620961261825071 : Int) * 176847933571516186009721154129994430321252553247105907508859579054247460202035958789156535343726985113647395172189291686272951345) * (6218308318267617776459097420775583299353348858595170386546078948191620844545002881403558989732519328043396884235585988614336846885023839835952072622080 : Int) = (-446403933822424766979653150772306552993856413607354083956483566666153989008267729486507586920193741141465728116210482406012222472184856688270469067439 : Int) * 176847933571516186009721154129994430321252553247105907508859579054247460202035958789156535343726985113647395172189291686272951345 * 16151450177318487731062590703313203374943763269078364640379425839458755440376630860788464908396154098814017881131392178219056745155906077495979409408 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082P03LogY) * q11EdgeS005G003082P03LogP6) / ((1 : Rat) - (q11EdgeS005G003082P03LogY ^ 2))))) = N3.frac (-446403933822424766979653150772306552993856413607354083956483566666153989008267729486507586920193741141465728116210482406012222472184856688270469067439) (6218308318267617776459097420775583299353348858595170386546078948191620844545002881403558989732519328043396884235585988614336846885023839835952072622080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G003082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6218308318267617776459097420775583299353348858595170386546078948191620844545002881403558989732519328043396884235585988614336846885023839835952072622080 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (593024093462716844221029035642202691970190893039242781309707541293298801855564392223697566006900723270740211890753363477166828812124618514628608000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-446403933822424766979653150772306552993856413607354083956483566666153989008267729486507586920193741141465728116210482406012222472184856688270469067439 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6218308318267617776459097420775583299353348858595170386546078948191620844545002881403558989732519328043396884235585988614336846885023839835952072622080) * (593024093462716844221029035642202691970190893039242781309707541293298801855564392223697566006900723270740211890753363477166828812124618514628608000000000000000000000 : Int) = (368480581744883494893408466437763335011362438770215577482095475994740845641192097402166582468530977166948051549974936942725791590998257345017452173812350421862892161 : Int) * 6218308318267617776459097420775583299353348858595170386546078948191620844545002881403558989732519328043396884235585988614336846885023839835952072622080 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082P03LogY) * q11EdgeS005G003082P03LogP6) / ((1 : Rat) - (q11EdgeS005G003082P03LogY ^ 2))))) + ((q11EdgeS005G003082P03LogK : Rat) * L2.lo)) = N3.frac (368480581744883494893408466437763335011362438770215577482095475994740845641192097402166582468530977166948051549974936942725791590998257345017452173812350421862892161) (593024093462716844221029035642202691970190893039242781309707541293298801855564392223697566006900723270740211890753363477166828812124618514628608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (176847933571516186009721154129994430321252553247105907508859579054247460202035958789156535343726985113647395172189291686272951345 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (16151450177318487731062590703313203374943763269078364640379425839458755440376630860788464908396154098814017881131392178219056745155906077495979409408 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (2072769439422539258819699140258527766451116286198390128848692982730540281515000960467852996577506442681132294745195329538112282295007946611984024207360 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-12695673677481055137109984945855195945653289023123397372784483037884951041369754276110196912330163276925720606072573958935346536 : Int) * 16151450177318487731062590703313203374943763269078364640379425839458755440376630860788464908396154098814017881131392178219056745155906077495979409408 + (5280948452677229491969201830991626891694591059806296355106794484033234634803338624104180083887312737265158334325986620961261825071 : Int) * 176847933571516186009721154129994430321252553247105907508859579054247460202035958789156535343726985113647395172189291686272951345) * (2072769439422539258819699140258527766451116286198390128848692982730540281515000960467852996577506442681132294745195329538112282295007946611984024207360 : Int) = (-148801311274141587637774280736946614725857001247933792450549483538435265192011992260305639373874333527082354507659891570613435013725052849366287920923 : Int) * 176847933571516186009721154129994430321252553247105907508859579054247460202035958789156535343726985113647395172189291686272951345 * 16151450177318487731062590703313203374943763269078364640379425839458755440376630860788464908396154098814017881131392178219056745155906077495979409408 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P03LogY) * q11EdgeS005G003082P03LogP6) / ((1 : Rat) - (q11EdgeS005G003082P03LogY ^ 2))))) = N3.frac (-148801311274141587637774280736946614725857001247933792450549483538435265192011992260305639373874333527082354507659891570613435013725052849366287920923) (2072769439422539258819699140258527766451116286198390128848692982730540281515000960467852996577506442681132294745195329538112282295007946611984024207360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2072769439422539258819699140258527766451116286198390128848692982730540281515000960467852996577506442681132294745195329538112282295007946611984024207360 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1023345805448 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (2072769439422539258819699140258527766451116286198390128848692982730540281515000960467852996577506442681132294745195329538112282295007946611984024207360 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-148801311274141587637774280736946614725857001247933792450549483538435265192011992260305639373874333527082354507659891570613435013725052849366287920923 : Int) * 1023345805448 + (1 : Int) * 2072769439422539258819699140258527766451116286198390128848692982730540281515000960467852996577506442681132294745195329538112282295007946611984024207360) * (2072769439422539258819699140258527766451116286198390128848692982730540281515000960467852996577506442681132294745195329538112282295007946611984024207360 : Int) = (-148801311272116104728294700747489534472343130818888644477341967593371391265893807056415490052233183983813086454817773155839724889687860800949823352603 : Int) * 2072769439422539258819699140258527766451116286198390128848692982730540281515000960467852996577506442681132294745195329538112282295007946611984024207360 * 1023345805448 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P03LogY) * q11EdgeS005G003082P03LogP6) / ((1 : Rat) - (q11EdgeS005G003082P03LogY ^ 2))))) + ((q11EdgeS005G003082P03LogUp - q11EdgeS005G003082P03LogDown) / q11EdgeS005G003082P03LogDown)) = N3.frac (-148801311272116104728294700747489534472343130818888644477341967593371391265893807056415490052233183983813086454817773155839724889687860800949823352603) (2072769439422539258819699140258527766451116286198390128848692982730540281515000960467852996577506442681132294745195329538112282295007946611984024207360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G003082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2072769439422539258819699140258527766451116286198390128848692982730540281515000960467852996577506442681132294745195329538112282295007946611984024207360 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (197674697820905614740343011880734230656730297679747593769902513764432933951854797407899188668966907756913403963584454492388942937374872838209536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-148801311272116104728294700747489534472343130818888644477341967593371391265893807056415490052233183983813086454817773155839724889687860800949823352603 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2072769439422539258819699140258527766451116286198390128848692982730540281515000960467852996577506442681132294745195329538112282295007946611984024207360) * (197674697820905614740343011880734230656730297679747593769902513764432933951854797407899188668966907756913403963584454492388942937374872838209536000000000000000000000 : Int) = (122826860581820996863508037499826648555820144797345461132128031130194624429948133930244286899352473297422003070899800525127819096901663055805382256908086630483913173 : Int) * 2072769439422539258819699140258527766451116286198390128848692982730540281515000960467852996577506442681132294745195329538112282295007946611984024207360 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P03LogY) * q11EdgeS005G003082P03LogP6) / ((1 : Rat) - (q11EdgeS005G003082P03LogY ^ 2))))) + ((q11EdgeS005G003082P03LogUp - q11EdgeS005G003082P03LogDown) / q11EdgeS005G003082P03LogDown)) + ((q11EdgeS005G003082P03LogK : Rat) * L2.hi)) = N3.frac (122826860581820996863508037499826648555820144797345461132128031130194624429948133930244286899352473297422003070899800525127819096901663055805382256908086630483913173) (197674697820905614740343011880734230656730297679747593769902513764432933951854797407899188668966907756913403963584454492388942937374872838209536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (593024093462716844221029035642202691970190893039242781309707541293298801855564392223697566006900723270740211890753363477166828812124618514628608000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (683190933900 : Int) * 593024093462716844221029035642202691970190893039242781309707541293298801855564392223697566006900723270740211890753363477166828812124618514628608000000000000000000000 ≤ (368480581744883494893408466437763335011362438770215577482095475994740845641192097402166582468530977166948051549974936942725791590998257345017452173812350421862892161 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (368480581744883494893408466437763335011362438770215577482095475994740845641192097402166582468530977166948051549974936942725791590998257345017452173812350421862892161 : Int) * 1099511627776 < ((683190933900 : Int)+1) * 593024093462716844221029035642202691970190893039242781309707541293298801855564392223697566006900723270740211890753363477166828812124618514628608000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082P03LogY) * q11EdgeS005G003082P03LogP6) / ((1 : Rat) - (q11EdgeS005G003082P03LogY ^ 2))))) + ((q11EdgeS005G003082P03LogK : Rat) * L2.lo))) = N3.frac (683190933900) 1099511627776 := root129_rdn_cert (683190933900 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (197674697820905614740343011880734230656730297679747593769902513764432933951854797407899188668966907756913403963584454492388942937374872838209536000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((683190933902 : Int)-1) * 197674697820905614740343011880734230656730297679747593769902513764432933951854797407899188668966907756913403963584454492388942937374872838209536000000000000000000000 < (122826860581820996863508037499826648555820144797345461132128031130194624429948133930244286899352473297422003070899800525127819096901663055805382256908086630483913173 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (122826860581820996863508037499826648555820144797345461132128031130194624429948133930244286899352473297422003070899800525127819096901663055805382256908086630483913173 : Int) * 1099511627776 ≤ (683190933902 : Int) * 197674697820905614740343011880734230656730297679747593769902513764432933951854797407899188668966907756913403963584454492388942937374872838209536000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P03LogY) * q11EdgeS005G003082P03LogP6) / ((1 : Rat) - (q11EdgeS005G003082P03LogY ^ 2))))) + ((q11EdgeS005G003082P03LogUp - q11EdgeS005G003082P03LogDown) / q11EdgeS005G003082P03LogDown)) + ((q11EdgeS005G003082P03LogK : Rat) * L2.hi))) = N3.frac (683190933902) 1099511627776 := root129_rup_cert (683190933902 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G003082P03LogPositive.lo = N3.frac (170797733475) (274877906944) := by simp only [q11EdgeS005G003082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G003082P03LogPositive.hi = N3.frac (341595466951) (549755813888) := by simp only [q11EdgeS005G003082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (683190933900 : Int) * 274877906944 = (170797733475 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G003082P03LogY) * q11EdgeS005G003082P03LogP6) / ((1 : Rat) - (q11EdgeS005G003082P03LogY ^ 2))))) + ((q11EdgeS005G003082P03LogK : Rat) * L2.lo))) = q11EdgeS005G003082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (683190933902 : Int) * 549755813888 = (341595466951 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G003082P03LogY * q11EdgeS005G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G003082P03LogY) * q11EdgeS005G003082P03LogP6) / ((1 : Rat) - (q11EdgeS005G003082P03LogY ^ 2))))) + ((q11EdgeS005G003082P03LogUp - q11EdgeS005G003082P03LogDown) / q11EdgeS005G003082P03LogDown)) + ((q11EdgeS005G003082P03LogK : Rat) * L2.hi))) = q11EdgeS005G003082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G003082P03LogValue : QI := ⟨((170797733475 : Rat) / 274877906944), ((341595466951 : Rat) / 549755813888)⟩
theorem q11EdgeS005G003082P03LogValue_exact : logI q11EdgeS005G003082P03LogArgument = q11EdgeS005G003082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G003082P03LogArgument q11EdgeS005G003082P03LogK q11EdgeS005G003082P03LogPositive q11EdgeS005G003082P03LogValue q11EdgeS005G003082P03LogK_exact q11EdgeS005G003082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P03LogArgument = N3.frac (7828040315874756210464484294341727046994161) (4205333770938123912558072074382161251562500) := by simp only [q11EdgeS005G003082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4205333770938123912558072074382161251562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4205333770938123912558072074382161251562500 < (7828040315874756210464484294341727046994161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G003082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P03LogPositive.lo = N3.frac (170797733475) (274877906944) := by simp only [q11EdgeS005G003082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G003082P03LogPositive.hi = N3.frac (341595466951) (549755813888) := by simp only [q11EdgeS005G003082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G003082P03LogValue.lo = N3.frac (170797733475) (274877906944) := by simp only [q11EdgeS005G003082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G003082P03LogValue.hi = N3.frac (341595466951) (549755813888) := by simp only [q11EdgeS005G003082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (170797733475 : Int) * 274877906944 = (170797733475 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G003082P03LogPositive.lo = q11EdgeS005G003082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (341595466951 : Int) * 549755813888 = (341595466951 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G003082P03LogPositive.hi = q11EdgeS005G003082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G003082P03AtanMagnitude : Rat := ((1606054300234773758631 : Rat) / 2290988847762500000000)
def q11EdgeS005G003082P03AtanReduced : Rat := ((1606054300234773758631 : Rat) / 2290988847762500000000)
def q11EdgeS005G003082P03AtanRatio : Rat := ((-448749342348404965476 : Rat) / 13982118291754321275893)
def q11EdgeS005G003082P03AtanDown : Rat := ((-8822073837 : Rat) / 274877906944)
def q11EdgeS005G003082P03AtanUp : Rat := ((-35288295347 : Rat) / 1099511627776)
def q11EdgeS005G003082P03AtanIndex : Nat := 3
theorem q11EdgeS005G003082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G003082P03AtanArgument = q11EdgeS005G003082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G003082P03AtanArgument = N3.frac (1606054300234773758631) (2290988847762500000000) := by simp only [q11EdgeS005G003082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (2290988847762500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 2290988847762500000000 ≤ (1606054300234773758631 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G003082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P03AtanMagnitude = N3.frac (1606054300234773758631) (2290988847762500000000) := by simp only [q11EdgeS005G003082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2290988847762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2290988847762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1606054300234773758631 : Int) * 2290988847762500000000 = (1606054300234773758631 : Int) * 2290988847762500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P03AtanArgument = q11EdgeS005G003082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G003082P03AtanMagnitude = q11EdgeS005G003082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G003082P03AtanMagnitude = N3.frac (1606054300234773758631) (2290988847762500000000) := by simp only [q11EdgeS005G003082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (2290988847762500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1606054300234773758631 : Int) * 1 ≤ (1 : Int) * 2290988847762500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G003082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G003082P03AtanReduced = N3.frac (1606054300234773758631) (2290988847762500000000) := by simp only [q11EdgeS005G003082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (2290988847762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2290988847762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1606054300234773758631 : Int) * 2290988847762500000000 = (1606054300234773758631 : Int) * 2290988847762500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P03AtanMagnitude = q11EdgeS005G003082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G003082P03AtanIndex_exact : atIdx q11EdgeS005G003082P03AtanReduced = q11EdgeS005G003082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G003082P03AtanReduced = N3.frac (1606054300234773758631) (2290988847762500000000) := by simp only [q11EdgeS005G003082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2290988847762500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2290988847762500000000 ≤ (1606054300234773758631 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (2290988847762500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 2290988847762500000000 ≤ (1606054300234773758631 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (2290988847762500000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 2290988847762500000000 ≤ (1606054300234773758631 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G003082P03AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G003082P03AtanIndex]
theorem q11EdgeS005G003082P03AtanRatio_exact : (q11EdgeS005G003082P03AtanReduced - (q11EdgeS005G003082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G003082P03AtanReduced * ((q11EdgeS005G003082P03AtanIndex : Rat) / 4)) = q11EdgeS005G003082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G003082P03AtanReduced = N3.frac (1606054300234773758631) (2290988847762500000000) := by simp only [q11EdgeS005G003082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G003082P03AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G003082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G003082P03AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G003082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2290988847762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2290988847762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1606054300234773758631 : Int) * 4 - (3 : Int) * 2290988847762500000000) * (2290988847762500000000 : Int) = (-112187335587101241369 : Int) * 2290988847762500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G003082P03AtanReduced - ((q11EdgeS005G003082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-112187335587101241369) (2290988847762500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2290988847762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1606054300234773758631 : Int) * (3 : Int) * (9163955391050000000000 : Int) = (4818162900704321275893 : Int) * 2290988847762500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G003082P03AtanReduced * ((q11EdgeS005G003082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (4818162900704321275893) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 9163955391050000000000 + (4818162900704321275893 : Int) * 1) * (9163955391050000000000 : Int) = (13982118291754321275893 : Int) * 1 * 9163955391050000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G003082P03AtanReduced * ((q11EdgeS005G003082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (13982118291754321275893) (9163955391050000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2290988847762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9163955391050000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13982118291754321275893 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (13982118291754321275893 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-112187335587101241369 : Int) * 9163955391050000000000 * (13982118291754321275893 : Int) = (-448749342348404965476 : Int) * 2290988847762500000000 * (13982118291754321275893 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G003082P03AtanReduced - ((q11EdgeS005G003082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P03AtanReduced * ((q11EdgeS005G003082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-448749342348404965476) (13982118291754321275893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G003082P03AtanRatio = N3.frac (-448749342348404965476) (13982118291754321275893) := by simp only [q11EdgeS005G003082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (13982118291754321275893 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (13982118291754321275893 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-448749342348404965476 : Int) * 13982118291754321275893 = (-448749342348404965476 : Int) * 13982118291754321275893 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G003082P03AtanReduced - ((q11EdgeS005G003082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G003082P03AtanReduced * ((q11EdgeS005G003082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G003082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G003082P03AtanDown_exact : rdn q11EdgeS005G003082P03AtanRatio = q11EdgeS005G003082P03AtanDown := by
  have hBridge1 : q11EdgeS005G003082P03AtanRatio = N3.frac (-448749342348404965476) (13982118291754321275893) := by simp only [q11EdgeS005G003082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (13982118291754321275893 : Nat) := by decide +kernel
  have hInt3 : (-35288295348 : Int) * 13982118291754321275893 ≤ (-448749342348404965476 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-448749342348404965476 : Int) * 1099511627776 < ((-35288295348 : Int)+1) * 13982118291754321275893 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G003082P03AtanRatio) = N3.frac (-35288295348) 1099511627776 := root129_rdn_cert (-35288295348 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P03AtanDown = N3.frac (-8822073837) (274877906944) := by simp only [q11EdgeS005G003082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-35288295348 : Int) * 274877906944 = (-8822073837 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G003082P03AtanRatio) = q11EdgeS005G003082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G003082P03AtanUp_exact : rup q11EdgeS005G003082P03AtanRatio = q11EdgeS005G003082P03AtanUp := by
  have hBridge1 : q11EdgeS005G003082P03AtanRatio = N3.frac (-448749342348404965476) (13982118291754321275893) := by simp only [q11EdgeS005G003082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (13982118291754321275893 : Nat) := by decide +kernel
  have hInt3 : ((-35288295347 : Int)-1) * 13982118291754321275893 < (-448749342348404965476 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-448749342348404965476 : Int) * 1099511627776 ≤ (-35288295347 : Int) * 13982118291754321275893 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G003082P03AtanRatio) = N3.frac (-35288295347) 1099511627776 := root129_rup_cert (-35288295347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G003082P03AtanUp = N3.frac (-35288295347) (1099511627776) := by simp only [q11EdgeS005G003082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-35288295347 : Int) * 1099511627776 = (-35288295347 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G003082P03AtanRatio) = q11EdgeS005G003082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G003082P03AtanH0 : Rat := ((947785438763032221203842441187722283292473392562541723182067326859812462657421073237561048208445933594005701086350917 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G003082P03AtanH1 : Rat := ((12540392126907300820361225498661417748645627298468042924353203064595864414446302887263421640841 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G003082P03AtanH2 : Rat := ((33190235982785304326929410457551727938495749299636129622818556646204917 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G003082P03AtanH3 : Rat := ((62748629149157781776209420656030014139001299831 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G003082P03AtanH4 : Rat := ((830436040103988238487375 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G003082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G003082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G003082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G003082P03AtanP1 : Rat := ((77828986785479902569 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G003082P03AtanP2 : Rat := ((6057351184054405297626807407805732799761 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G003082P03AtanP3 : Rat := ((471437505258781351024593686541950798398114121981917866486009 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G003082P03AtanP4 : Rat := ((36691503366965305843994188420033914328999686083075419691589290604064699721657121 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G003082P03AtanP5 : Rat := ((2855662530686934140811985762168023071807383036982438111886493115402023070175623459848782822305043849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G003082P03AtanP6 : Rat := ((222253321364623494002095070082292700318527777732550976679709118156395370973445970224881445355072360190613796509792748081 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G003082P03AtanH6_exact : hsum (-q11EdgeS005G003082P03AtanDown ^ 2) 6 0 = q11EdgeS005G003082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G003082P03AtanDown = N3.frac (-8822073837) (274877906944) := by simp only [q11EdgeS005G003082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8822073837 : Int) * (-8822073837 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (77828986785479902569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P03AtanDown ^ 2) = (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) := pow_two q11EdgeS005G003082P03AtanDown
  have hBridge8 : (q11EdgeS005G003082P03AtanDown ^ 2) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P03AtanDown ^ 2)) = N3.frac (-77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G003082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G003082P03AtanH5_exact : hsum (-q11EdgeS005G003082P03AtanDown ^ 2) 5 1 = q11EdgeS005G003082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G003082P03AtanDown = N3.frac (-8822073837) (274877906944) := by simp only [q11EdgeS005G003082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8822073837 : Int) * (-8822073837 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (77828986785479902569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P03AtanDown ^ 2) = (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) := pow_two q11EdgeS005G003082P03AtanDown
  have hBridge8 : (q11EdgeS005G003082P03AtanDown ^ 2) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P03AtanDown ^ 2)) = N3.frac (-77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G003082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-77828986785479902569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH6)) = q11EdgeS005G003082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P03AtanDown ^ 2) 5 0 q11EdgeS005G003082P03AtanH6 q11EdgeS005G003082P03AtanH5 q11EdgeS005G003082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f9a56ec3a58e48da : q11EdgeS005G003082P03AtanH4 = N3.frac (830436040103988238487375) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P03AtanH4_exact : hsum (-q11EdgeS005G003082P03AtanDown ^ 2) 4 2 = q11EdgeS005G003082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G003082P03AtanDown = N3.frac (-8822073837) (274877906944) := by simp only [q11EdgeS005G003082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8822073837 : Int) * (-8822073837 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (77828986785479902569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P03AtanDown ^ 2) = (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) := pow_two q11EdgeS005G003082P03AtanDown
  have hBridge8 : (q11EdgeS005G003082P03AtanDown ^ 2) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P03AtanDown ^ 2)) = N3.frac (-77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P03AtanH4 = N3.frac (830436040103988238487375) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f9a56ec3a58e48da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G003082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-77828986785479902569 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-77828986785479902569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH5) = N3.frac (-77828986785479902569) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-77828986785479902569 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830436040103988238487375 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH5)) = N3.frac (830436040103988238487375) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830436040103988238487375 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830436040103988238487375 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH5)) = q11EdgeS005G003082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P03AtanDown ^ 2) 4 1 q11EdgeS005G003082P03AtanH5 q11EdgeS005G003082P03AtanH4 q11EdgeS005G003082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a177ddd840e0dcc8 : q11EdgeS005G003082P03AtanH3 = N3.frac (62748629149157781776209420656030014139001299831) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P03AtanH3_exact : hsum (-q11EdgeS005G003082P03AtanDown ^ 2) 3 3 = q11EdgeS005G003082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G003082P03AtanDown = N3.frac (-8822073837) (274877906944) := by simp only [q11EdgeS005G003082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8822073837 : Int) * (-8822073837 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (77828986785479902569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P03AtanDown ^ 2) = (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) := pow_two q11EdgeS005G003082P03AtanDown
  have hBridge8 : (q11EdgeS005G003082P03AtanDown ^ 2) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P03AtanDown ^ 2)) = N3.frac (-77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P03AtanH3 = N3.frac (62748629149157781776209420656030014139001299831) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a177ddd840e0dcc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P03AtanH4 = N3.frac (830436040103988238487375) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f9a56ec3a58e48da
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-77828986785479902569 : Int) * (830436040103988238487375 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-7181332843493284336451714249681694548507375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH4) = N3.frac (-7181332843493284336451714249681694548507375) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-7181332843493284336451714249681694548507375 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62748629149157781776209420656030014139001299831 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH4)) = N3.frac (62748629149157781776209420656030014139001299831) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62748629149157781776209420656030014139001299831 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62748629149157781776209420656030014139001299831 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH4)) = q11EdgeS005G003082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P03AtanDown ^ 2) 3 2 q11EdgeS005G003082P03AtanH4 q11EdgeS005G003082P03AtanH3 q11EdgeS005G003082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fbc178975a84e996 : q11EdgeS005G003082P03AtanH2 = N3.frac (33190235982785304326929410457551727938495749299636129622818556646204917) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P03AtanH2_exact : hsum (-q11EdgeS005G003082P03AtanDown ^ 2) 2 4 = q11EdgeS005G003082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G003082P03AtanDown = N3.frac (-8822073837) (274877906944) := by simp only [q11EdgeS005G003082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8822073837 : Int) * (-8822073837 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (77828986785479902569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P03AtanDown ^ 2) = (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) := pow_two q11EdgeS005G003082P03AtanDown
  have hBridge8 : (q11EdgeS005G003082P03AtanDown ^ 2) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P03AtanDown ^ 2)) = N3.frac (-77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P03AtanH2 = N3.frac (33190235982785304326929410457551727938495749299636129622818556646204917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fbc178975a84e996
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P03AtanH3 = N3.frac (62748629149157781776209420656030014139001299831) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a177ddd840e0dcc8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-77828986785479902569 : Int) * (62748629149157781776209420656030014139001299831 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-4883662228856780020070425931291410285042525786771134780218236165839 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH3) = N3.frac (-4883662228856780020070425931291410285042525786771134780218236165839) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-4883662228856780020070425931291410285042525786771134780218236165839 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33190235982785304326929410457551727938495749299636129622818556646204917 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH3)) = N3.frac (33190235982785304326929410457551727938495749299636129622818556646204917) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33190235982785304326929410457551727938495749299636129622818556646204917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33190235982785304326929410457551727938495749299636129622818556646204917 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH3)) = q11EdgeS005G003082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P03AtanDown ^ 2) 2 3 q11EdgeS005G003082P03AtanH3 q11EdgeS005G003082P03AtanH2 q11EdgeS005G003082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_49424685878da09d : q11EdgeS005G003082P03AtanH1 = N3.frac (12540392126907300820361225498661417748645627298468042924353203064595864414446302887263421640841) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P03AtanH1_exact : hsum (-q11EdgeS005G003082P03AtanDown ^ 2) 1 5 = q11EdgeS005G003082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G003082P03AtanDown = N3.frac (-8822073837) (274877906944) := by simp only [q11EdgeS005G003082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8822073837 : Int) * (-8822073837 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (77828986785479902569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P03AtanDown ^ 2) = (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) := pow_two q11EdgeS005G003082P03AtanDown
  have hBridge8 : (q11EdgeS005G003082P03AtanDown ^ 2) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P03AtanDown ^ 2)) = N3.frac (-77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P03AtanH1 = N3.frac (12540392126907300820361225498661417748645627298468042924353203064595864414446302887263421640841) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_49424685878da09d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P03AtanH2 = N3.frac (33190235982785304326929410457551727938495749299636129622818556646204917) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fbc178975a84e996
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-77828986785479902569 : Int) * (33190235982785304326929410457551727938495749299636129622818556646204917 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-2583162437711157017466647313450574477139335504708126521807367809041464031950407608768731773 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH2) = N3.frac (-2583162437711157017466647313450574477139335504708126521807367809041464031950407608768731773) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-2583162437711157017466647313450574477139335504708126521807367809041464031950407608768731773 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12540392126907300820361225498661417748645627298468042924353203064595864414446302887263421640841 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH2)) = N3.frac (12540392126907300820361225498661417748645627298468042924353203064595864414446302887263421640841) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12540392126907300820361225498661417748645627298468042924353203064595864414446302887263421640841 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12540392126907300820361225498661417748645627298468042924353203064595864414446302887263421640841 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH2)) = q11EdgeS005G003082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P03AtanDown ^ 2) 1 4 q11EdgeS005G003082P03AtanH2 q11EdgeS005G003082P03AtanH1 q11EdgeS005G003082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7282426ff9a1cf05 : q11EdgeS005G003082P03AtanH0 = N3.frac (947785438763032221203842441187722283292473392562541723182067326859812462657421073237561048208445933594005701086350917) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P03AtanH0_exact : hsum (-q11EdgeS005G003082P03AtanDown ^ 2) 0 6 = q11EdgeS005G003082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G003082P03AtanDown = N3.frac (-8822073837) (274877906944) := by simp only [q11EdgeS005G003082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8822073837 : Int) * (-8822073837 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (77828986785479902569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G003082P03AtanDown ^ 2) = (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) := pow_two q11EdgeS005G003082P03AtanDown
  have hBridge8 : (q11EdgeS005G003082P03AtanDown ^ 2) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G003082P03AtanDown ^ 2)) = N3.frac (-77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G003082P03AtanH0 = N3.frac (947785438763032221203842441187722283292473392562541723182067326859812462657421073237561048208445933594005701086350917) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7282426ff9a1cf05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G003082P03AtanH1 = N3.frac (12540392126907300820361225498661417748645627298468042924353203064595864414446302887263421640841) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_49424685878da09d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-77828986785479902569 : Int) * (12540392126907300820361225498661417748645627298468042924353203064595864414446302887263421640841 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-325335337709934841621961221983423892257833633033087265438483179850217469230557099594733549722349012903784930406843 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH1) = N3.frac (-325335337709934841621961221983423892257833633033087265438483179850217469230557099594733549722349012903784930406843) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-325335337709934841621961221983423892257833633033087265438483179850217469230557099594733549722349012903784930406843 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947785438763032221203842441187722283292473392562541723182067326859812462657421073237561048208445933594005701086350917 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH1)) = N3.frac (947785438763032221203842441187722283292473392562541723182067326859812462657421073237561048208445933594005701086350917) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947785438763032221203842441187722283292473392562541723182067326859812462657421073237561048208445933594005701086350917 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947785438763032221203842441187722283292473392562541723182067326859812462657421073237561048208445933594005701086350917 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G003082P03AtanDown ^ 2)) * q11EdgeS005G003082P03AtanH1)) = q11EdgeS005G003082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G003082P03AtanDown ^ 2) 0 5 q11EdgeS005G003082P03AtanH1 q11EdgeS005G003082P03AtanH0 q11EdgeS005G003082P03AtanH1_exact hBridge33
theorem q11EdgeS005G003082P03AtanP0_exact : (q11EdgeS005G003082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G003082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G003082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G003082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_80e017eeb9d86ff0 : q11EdgeS005G003082P03AtanP1 = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P03AtanP1_exact : (q11EdgeS005G003082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G003082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G003082P03AtanP1 = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_80e017eeb9d86ff0
  have hBridge2 : q11EdgeS005G003082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G003082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G003082P03AtanDown = N3.frac (-8822073837) (274877906944) := by simp only [q11EdgeS005G003082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8822073837 : Int) * (-8822073837 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (77828986785479902569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P03AtanDown ^ 2) = (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) := pow_two q11EdgeS005G003082P03AtanDown
  have hBridge10 : (q11EdgeS005G003082P03AtanDown ^ 2) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (77828986785479902569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (77828986785479902569 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P03AtanP0 * (q11EdgeS005G003082P03AtanDown ^ 2)) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77828986785479902569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (77828986785479902569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P03AtanP0 * (q11EdgeS005G003082P03AtanDown ^ 2)) = q11EdgeS005G003082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P03AtanDown ^ 2) 0 q11EdgeS005G003082P03AtanP0 q11EdgeS005G003082P03AtanP1 q11EdgeS005G003082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e82b20d378db776c : q11EdgeS005G003082P03AtanP2 = N3.frac (6057351184054405297626807407805732799761) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P03AtanP2_exact : (q11EdgeS005G003082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G003082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G003082P03AtanP2 = N3.frac (6057351184054405297626807407805732799761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e82b20d378db776c
  have hBridge2 : q11EdgeS005G003082P03AtanP1 = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_80e017eeb9d86ff0
  have hBridge3 : q11EdgeS005G003082P03AtanDown = N3.frac (-8822073837) (274877906944) := by simp only [q11EdgeS005G003082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8822073837 : Int) * (-8822073837 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (77828986785479902569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P03AtanDown ^ 2) = (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) := pow_two q11EdgeS005G003082P03AtanDown
  have hBridge10 : (q11EdgeS005G003082P03AtanDown ^ 2) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77828986785479902569 : Int) * (77828986785479902569 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (6057351184054405297626807407805732799761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P03AtanP1 * (q11EdgeS005G003082P03AtanDown ^ 2)) = N3.frac (6057351184054405297626807407805732799761) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6057351184054405297626807407805732799761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (6057351184054405297626807407805732799761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P03AtanP1 * (q11EdgeS005G003082P03AtanDown ^ 2)) = q11EdgeS005G003082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P03AtanDown ^ 2) 1 q11EdgeS005G003082P03AtanP1 q11EdgeS005G003082P03AtanP2 q11EdgeS005G003082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_216187b6c6459c84 : q11EdgeS005G003082P03AtanP3 = N3.frac (471437505258781351024593686541950798398114121981917866486009) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P03AtanP3_exact : (q11EdgeS005G003082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G003082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G003082P03AtanP3 = N3.frac (471437505258781351024593686541950798398114121981917866486009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_216187b6c6459c84
  have hBridge2 : q11EdgeS005G003082P03AtanP2 = N3.frac (6057351184054405297626807407805732799761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e82b20d378db776c
  have hBridge3 : q11EdgeS005G003082P03AtanDown = N3.frac (-8822073837) (274877906944) := by simp only [q11EdgeS005G003082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8822073837 : Int) * (-8822073837 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (77828986785479902569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P03AtanDown ^ 2) = (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) := pow_two q11EdgeS005G003082P03AtanDown
  have hBridge10 : (q11EdgeS005G003082P03AtanDown ^ 2) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6057351184054405297626807407805732799761 : Int) * (77828986785479902569 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (471437505258781351024593686541950798398114121981917866486009 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P03AtanP2 * (q11EdgeS005G003082P03AtanDown ^ 2)) = N3.frac (471437505258781351024593686541950798398114121981917866486009) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (471437505258781351024593686541950798398114121981917866486009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (471437505258781351024593686541950798398114121981917866486009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P03AtanP2 * (q11EdgeS005G003082P03AtanDown ^ 2)) = q11EdgeS005G003082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P03AtanDown ^ 2) 2 q11EdgeS005G003082P03AtanP2 q11EdgeS005G003082P03AtanP3 q11EdgeS005G003082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a81d75c05c854912 : q11EdgeS005G003082P03AtanP4 = N3.frac (36691503366965305843994188420033914328999686083075419691589290604064699721657121) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P03AtanP4_exact : (q11EdgeS005G003082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G003082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G003082P03AtanP4 = N3.frac (36691503366965305843994188420033914328999686083075419691589290604064699721657121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a81d75c05c854912
  have hBridge2 : q11EdgeS005G003082P03AtanP3 = N3.frac (471437505258781351024593686541950798398114121981917866486009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_216187b6c6459c84
  have hBridge3 : q11EdgeS005G003082P03AtanDown = N3.frac (-8822073837) (274877906944) := by simp only [q11EdgeS005G003082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8822073837 : Int) * (-8822073837 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (77828986785479902569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P03AtanDown ^ 2) = (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) := pow_two q11EdgeS005G003082P03AtanDown
  have hBridge10 : (q11EdgeS005G003082P03AtanDown ^ 2) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (471437505258781351024593686541950798398114121981917866486009 : Int) * (77828986785479902569 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (36691503366965305843994188420033914328999686083075419691589290604064699721657121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P03AtanP3 * (q11EdgeS005G003082P03AtanDown ^ 2)) = N3.frac (36691503366965305843994188420033914328999686083075419691589290604064699721657121) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36691503366965305843994188420033914328999686083075419691589290604064699721657121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (36691503366965305843994188420033914328999686083075419691589290604064699721657121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P03AtanP3 * (q11EdgeS005G003082P03AtanDown ^ 2)) = q11EdgeS005G003082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P03AtanDown ^ 2) 3 q11EdgeS005G003082P03AtanP3 q11EdgeS005G003082P03AtanP4 q11EdgeS005G003082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7f9768b8decf1664 : q11EdgeS005G003082P03AtanP5 = N3.frac (2855662530686934140811985762168023071807383036982438111886493115402023070175623459848782822305043849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P03AtanP5_exact : (q11EdgeS005G003082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G003082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G003082P03AtanP5 = N3.frac (2855662530686934140811985762168023071807383036982438111886493115402023070175623459848782822305043849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7f9768b8decf1664
  have hBridge2 : q11EdgeS005G003082P03AtanP4 = N3.frac (36691503366965305843994188420033914328999686083075419691589290604064699721657121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a81d75c05c854912
  have hBridge3 : q11EdgeS005G003082P03AtanDown = N3.frac (-8822073837) (274877906944) := by simp only [q11EdgeS005G003082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8822073837 : Int) * (-8822073837 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (77828986785479902569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P03AtanDown ^ 2) = (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) := pow_two q11EdgeS005G003082P03AtanDown
  have hBridge10 : (q11EdgeS005G003082P03AtanDown ^ 2) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36691503366965305843994188420033914328999686083075419691589290604064699721657121 : Int) * (77828986785479902569 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (2855662530686934140811985762168023071807383036982438111886493115402023070175623459848782822305043849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P03AtanP4 * (q11EdgeS005G003082P03AtanDown ^ 2)) = N3.frac (2855662530686934140811985762168023071807383036982438111886493115402023070175623459848782822305043849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2855662530686934140811985762168023071807383036982438111886493115402023070175623459848782822305043849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (2855662530686934140811985762168023071807383036982438111886493115402023070175623459848782822305043849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P03AtanP4 * (q11EdgeS005G003082P03AtanDown ^ 2)) = q11EdgeS005G003082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P03AtanDown ^ 2) 4 q11EdgeS005G003082P03AtanP4 q11EdgeS005G003082P03AtanP5 q11EdgeS005G003082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_49a85cc70e950ac6 : q11EdgeS005G003082P03AtanP6 = N3.frac (222253321364623494002095070082292700318527777732550976679709118156395370973445970224881445355072360190613796509792748081) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P03AtanP6_exact : (q11EdgeS005G003082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G003082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G003082P03AtanP6 = N3.frac (222253321364623494002095070082292700318527777732550976679709118156395370973445970224881445355072360190613796509792748081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_49a85cc70e950ac6
  have hBridge2 : q11EdgeS005G003082P03AtanP5 = N3.frac (2855662530686934140811985762168023071807383036982438111886493115402023070175623459848782822305043849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7f9768b8decf1664
  have hBridge3 : q11EdgeS005G003082P03AtanDown = N3.frac (-8822073837) (274877906944) := by simp only [q11EdgeS005G003082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8822073837 : Int) * (-8822073837 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (77828986785479902569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G003082P03AtanDown ^ 2) = (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanDown) := pow_two q11EdgeS005G003082P03AtanDown
  have hBridge10 : (q11EdgeS005G003082P03AtanDown ^ 2) = N3.frac (77828986785479902569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2855662530686934140811985762168023071807383036982438111886493115402023070175623459848782822305043849 : Int) * (77828986785479902569 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (222253321364623494002095070082292700318527777732550976679709118156395370973445970224881445355072360190613796509792748081 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G003082P03AtanP5 * (q11EdgeS005G003082P03AtanDown ^ 2)) = N3.frac (222253321364623494002095070082292700318527777732550976679709118156395370973445970224881445355072360190613796509792748081) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222253321364623494002095070082292700318527777732550976679709118156395370973445970224881445355072360190613796509792748081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (222253321364623494002095070082292700318527777732550976679709118156395370973445970224881445355072360190613796509792748081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G003082P03AtanP5 * (q11EdgeS005G003082P03AtanDown ^ 2)) = q11EdgeS005G003082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G003082P03AtanDown ^ 2) 5 q11EdgeS005G003082P03AtanP5 q11EdgeS005G003082P03AtanP6 q11EdgeS005G003082P03AtanP5_exact hBridge19
def q11EdgeS005G003082P03AtanSeries : QI := ⟨((-8213036317404287500479528627097525885076276871961094404263734392189017976970402161904310791776250839604563499322059280410628461366438645068967922609117 : Rat) / (5005 * 2 ^ 494)), ((-8213036317171466518803393714986923973814206066977985584897125255914742387300018401291261666076990197186344897771464465548529462737349763279244092265507 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G003082P03AtanShifted : QI := ⟨((14926568056029158189328651854530605251506052933438683130449170862820411009506449142840215006014591084367571766544405680567713113975171307138121631831303607068375342259 : Rat) / (477313995361328125 * 2 ^ 494)), ((14926568056051361728407566905704171104714637340338405197263336094647311219008234829417410372778299194911592832541483530757092752060417581892442398624499803016844845901 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G003082P03AtanPositive : QI := ⟨((14926568056029158189328651854530605251506052933438683130449170862820411009506449142840215006014591084367571766544405680567713113975171307138121631831303607068375342259 : Rat) / (477313995361328125 * 2 ^ 494)), ((14926568056051361728407566905704171104714637340338405197263336094647311219008234829417410372778299194911592832541483530757092752060417581892442398624499803016844845901 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G003082P03AtanValue : QI := ⟨((672260765105 : Rat) / 1099511627776), ((672260765107 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_98fc9f8bd4072701 : q11EdgeS005G003082P03AtanSeries.lo = N3.frac (-8213036317404287500479528627097525885076276871961094404263734392189017976970402161904310791776250839604563499322059280410628461366438645068967922609117) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_002861de6d3a1fd0 : q11EdgeS005G003082P03AtanSeries.hi = N3.frac (-8213036317171466518803393714986923973814206066977985584897125255914742387300018401291261666076990197186344897771464465548529462737349763279244092265507) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P03AtanSeries_exact : atser q11EdgeS005G003082P03AtanRatio = q11EdgeS005G003082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G003082P03AtanRatio q11EdgeS005G003082P03AtanDown q11EdgeS005G003082P03AtanUp q11EdgeS005G003082P03AtanH0 q11EdgeS005G003082P03AtanP6 q11EdgeS005G003082P03AtanSeries
    q11EdgeS005G003082P03AtanDown_exact q11EdgeS005G003082P03AtanUp_exact q11EdgeS005G003082P03AtanH0_exact q11EdgeS005G003082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P03AtanDown = N3.frac (-8822073837) (274877906944) := by simp only [q11EdgeS005G003082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082P03AtanUp = N3.frac (-35288295347) (1099511627776) := by simp only [q11EdgeS005G003082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G003082P03AtanH0 = N3.frac (947785438763032221203842441187722283292473392562541723182067326859812462657421073237561048208445933594005701086350917) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_7282426ff9a1cf05
  have hBridge7 : q11EdgeS005G003082P03AtanP6 = N3.frac (222253321364623494002095070082292700318527777732550976679709118156395370973445970224881445355072360190613796509792748081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_49a85cc70e950ac6
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-8822073837 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G003082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-8822073837 : Int) * (947785438763032221203842441187722283292473392562541723182067326859812462657421073237561048208445933594005701086350917 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-8361433122400912201470415044272415961056431735544629722305412551862478893536573944101548209090026593188717075582738902666658529 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanH0) = N3.frac (-8361433122400912201470415044272415961056431735544629722305412551862478893536573944101548209090026593188717075582738902666658529) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G003082P03AtanDown) = N3.frac (8822073837) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-8822073837) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (8822073837 : Int) * (222253321364623494002095070082292700318527777732550976679709118156395370973445970224881445355072360190613796509792748081 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1960735211597198063791409340959675868456165474292089154634858940057877276492746915654007605493729044079454307160284517137722056797 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G003082P03AtanDown) * q11EdgeS005G003082P03AtanP6) = N3.frac (1960735211597198063791409340959675868456165474292089154634858940057877276492746915654007605493729044079454307160284517137722056797) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1960735211597198063791409340959675868456165474292089154634858940057877276492746915654007605493729044079454307160284517137722056797 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1960735211597198063791409340959675868456165474292089154634858940057877276492746915654007605493729044079454307160284517137722056797 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G003082P03AtanDown) * q11EdgeS005G003082P03AtanP6) / (13 : Rat)) = N3.frac (1960735211597198063791409340959675868456165474292089154634858940057877276492746915654007605493729044079454307160284517137722056797) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-8361433122400912201470415044272415961056431735544629722305412551862478893536573944101548209090026593188717075582738902666658529 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1960735211597198063791409340959675868456165474292089154634858940057877276492746915654007605493729044079454307160284517137722056797 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-8213036317404287500479528627097525885076276871961094404263734392189017976970402161904310791776250839604563499322059280410628461366438645068967922609117 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanH0) - (((-q11EdgeS005G003082P03AtanDown) * q11EdgeS005G003082P03AtanP6) / (13 : Rat))) = N3.frac (-8213036317404287500479528627097525885076276871961094404263734392189017976970402161904310791776250839604563499322059280410628461366438645068967922609117) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-8361433122400912201470415044272415961056431735544629722305412551862478893536573944101548209090026593188717075582738902666658529 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1960735211597198063791409340959675868456165474292089154634858940057877276492746915654007605493729044079454307160284517137722056797 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-8213036317404287498969762514167683375956891679422143985552486976984109327901560778059745288876835714550977643091887916469448644853019566872921938875427 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanH0) + (((-q11EdgeS005G003082P03AtanDown) * q11EdgeS005G003082P03AtanP6) / (13 : Rat))) = N3.frac (-8213036317404287498969762514167683375956891679422143985552486976984109327901560778059745288876835714550977643091887916469448644853019566872921938875427) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-35288295347 : Int) * 274877906944 - (-8822073837 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G003082P03AtanUp - q11EdgeS005G003082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-8213036317404287498969762514167683375956891679422143985552486976984109327901560778059745288876835714550977643091887916469448644853019566872921938875427 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (-8213036317171466518803393714986923973814206066977985584897125255914742387300018401291261666076990197186344897771464465548529462737349763279244092265507 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanH0) + (((-q11EdgeS005G003082P03AtanDown) * q11EdgeS005G003082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P03AtanUp - q11EdgeS005G003082P03AtanDown)) = N3.frac (-8213036317171466518803393714986923973814206066977985584897125255914742387300018401291261666076990197186344897771464465548529462737349763279244092265507) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G003082P03AtanSeries.lo = N3.frac (-8213036317404287500479528627097525885076276871961094404263734392189017976970402161904310791776250839604563499322059280410628461366438645068967922609117) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_98fc9f8bd4072701
  have hBridge53 : q11EdgeS005G003082P03AtanSeries.hi = N3.frac (-8213036317171466518803393714986923973814206066977985584897125255914742387300018401291261666076990197186344897771464465548529462737349763279244092265507) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_002861de6d3a1fd0
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-8213036317404287500479528627097525885076276871961094404263734392189017976970402161904310791776250839604563499322059280410628461366438645068967922609117 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-8213036317404287500479528627097525885076276871961094404263734392189017976970402161904310791776250839604563499322059280410628461366438645068967922609117 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanH0) - (((-q11EdgeS005G003082P03AtanDown) * q11EdgeS005G003082P03AtanP6) / (13 : Rat))) = q11EdgeS005G003082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-8213036317171466518803393714986923973814206066977985584897125255914742387300018401291261666076990197186344897771464465548529462737349763279244092265507 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (-8213036317171466518803393714986923973814206066977985584897125255914742387300018401291261666076990197186344897771464465548529462737349763279244092265507 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G003082P03AtanDown * q11EdgeS005G003082P03AtanH0) + (((-q11EdgeS005G003082P03AtanDown) * q11EdgeS005G003082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G003082P03AtanUp - q11EdgeS005G003082P03AtanDown)) = q11EdgeS005G003082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7ad42e85614042d0 : q11EdgeS005G003082P03AtanShifted.lo = N3.frac (14926568056029158189328651854530605251506052933438683130449170862820411009506449142840215006014591084367571766544405680567713113975171307138121631831303607068375342259) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_772d19067aa0375a : q11EdgeS005G003082P03AtanShifted.hi = N3.frac (14926568056051361728407566905704171104714637340338405197263336094647311219008234829417410372778299194911592832541483530757092752060417581892442398624499803016844845901) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P03AtanShifted_exact : atanS q11EdgeS005G003082P03AtanReduced = q11EdgeS005G003082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G003082P03AtanReduced q11EdgeS005G003082P03AtanRatio q11EdgeS005G003082P03AtanIndex q11EdgeS005G003082P03AtanSeries q11EdgeS005G003082P03AtanShifted
    q11EdgeS005G003082P03AtanIndex_exact q11EdgeS005G003082P03AtanRatio_exact q11EdgeS005G003082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G003082P03AtanSeries.lo = N3.frac (-8213036317404287500479528627097525885076276871961094404263734392189017976970402161904310791776250839604563499322059280410628461366438645068967922609117) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_98fc9f8bd4072701
  have hBridge9 : q11EdgeS005G003082P03AtanSeries.hi = N3.frac (-8213036317171466518803393714986923973814206066977985584897125255914742387300018401291261666076990197186344897771464465548529462737349763279244092265507) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_002861de6d3a1fd0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-8213036317404287500479528627097525885076276871961094404263734392189017976970402161904310791776250839604563499322059280410628461366438645068967922609117 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (14926568056029158189328651854530605251506052933438683130449170862820411009506449142840215006014591084367571766544405680567713113975171307138121631831303607068375342259 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G003082P03AtanSeries.lo) = N3.frac (14926568056029158189328651854530605251506052933438683130449170862820411009506449142840215006014591084367571766544405680567713113975171307138121631831303607068375342259) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (-8213036317171466518803393714986923973814206066977985584897125255914742387300018401291261666076990197186344897771464465548529462737349763279244092265507 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (14926568056051361728407566905704171104714637340338405197263336094647311219008234829417410372778299194911592832541483530757092752060417581892442398624499803016844845901 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G003082P03AtanSeries.hi) = N3.frac (14926568056051361728407566905704171104714637340338405197263336094647311219008234829417410372778299194911592832541483530757092752060417581892442398624499803016844845901) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G003082P03AtanShifted.lo = N3.frac (14926568056029158189328651854530605251506052933438683130449170862820411009506449142840215006014591084367571766544405680567713113975171307138121631831303607068375342259) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7ad42e85614042d0
  have hBridge21 : q11EdgeS005G003082P03AtanShifted.hi = N3.frac (14926568056051361728407566905704171104714637340338405197263336094647311219008234829417410372778299194911592832541483530757092752060417581892442398624499803016844845901) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_772d19067aa0375a
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (14926568056029158189328651854530605251506052933438683130449170862820411009506449142840215006014591084367571766544405680567713113975171307138121631831303607068375342259 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (14926568056029158189328651854530605251506052933438683130449170862820411009506449142840215006014591084367571766544405680567713113975171307138121631831303607068375342259 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G003082P03AtanSeries.lo) = q11EdgeS005G003082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (14926568056051361728407566905704171104714637340338405197263336094647311219008234829417410372778299194911592832541483530757092752060417581892442398624499803016844845901 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (14926568056051361728407566905704171104714637340338405197263336094647311219008234829417410372778299194911592832541483530757092752060417581892442398624499803016844845901 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G003082P03AtanSeries.hi) = q11EdgeS005G003082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G003082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_48dbbcef224bc3f1 : q11EdgeS005G003082P03AtanPositive.lo = N3.frac (14926568056029158189328651854530605251506052933438683130449170862820411009506449142840215006014591084367571766544405680567713113975171307138121631831303607068375342259) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e477c65574c7721 : q11EdgeS005G003082P03AtanPositive.hi = N3.frac (14926568056051361728407566905704171104714637340338405197263336094647311219008234829417410372778299194911592832541483530757092752060417581892442398624499803016844845901) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G003082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G003082P03AtanPositive_exact : atanP q11EdgeS005G003082P03AtanMagnitude = q11EdgeS005G003082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G003082P03AtanMagnitude q11EdgeS005G003082P03AtanReduced q11EdgeS005G003082P03AtanShifted q11EdgeS005G003082P03AtanPositive
    q11EdgeS005G003082P03AtanReduced_exact q11EdgeS005G003082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P03AtanMagnitude = N3.frac (1606054300234773758631) (2290988847762500000000) := by simp only [q11EdgeS005G003082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (2290988847762500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1606054300234773758631 : Int) * 1 ≤ (1 : Int) * 2290988847762500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G003082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P03AtanShifted.lo = N3.frac (14926568056029158189328651854530605251506052933438683130449170862820411009506449142840215006014591084367571766544405680567713113975171307138121631831303607068375342259) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7ad42e85614042d0
  have hBridge10 : q11EdgeS005G003082P03AtanShifted.hi = N3.frac (14926568056051361728407566905704171104714637340338405197263336094647311219008234829417410372778299194911592832541483530757092752060417581892442398624499803016844845901) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_772d19067aa0375a
  have hBridge11 : q11EdgeS005G003082P03AtanPositive.lo = N3.frac (14926568056029158189328651854530605251506052933438683130449170862820411009506449142840215006014591084367571766544405680567713113975171307138121631831303607068375342259) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_48dbbcef224bc3f1
  have hBridge12 : q11EdgeS005G003082P03AtanPositive.hi = N3.frac (14926568056051361728407566905704171104714637340338405197263336094647311219008234829417410372778299194911592832541483530757092752060417581892442398624499803016844845901) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2e477c65574c7721
  have hInt13 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (14926568056029158189328651854530605251506052933438683130449170862820411009506449142840215006014591084367571766544405680567713113975171307138121631831303607068375342259 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (14926568056029158189328651854530605251506052933438683130449170862820411009506449142840215006014591084367571766544405680567713113975171307138121631831303607068375342259 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G003082P03AtanShifted.lo = q11EdgeS005G003082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (14926568056051361728407566905704171104714637340338405197263336094647311219008234829417410372778299194911592832541483530757092752060417581892442398624499803016844845901 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (14926568056051361728407566905704171104714637340338405197263336094647311219008234829417410372778299194911592832541483530757092752060417581892442398624499803016844845901 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G003082P03AtanShifted.hi = q11EdgeS005G003082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G003082P03AtanValue_exact : atanI q11EdgeS005G003082P03AtanArgument = q11EdgeS005G003082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G003082P03AtanArgument q11EdgeS005G003082P03AtanMagnitude q11EdgeS005G003082P03AtanPositive q11EdgeS005G003082P03AtanValue
    q11EdgeS005G003082P03AtanMagnitude_exact q11EdgeS005G003082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P03AtanArgument = N3.frac (1606054300234773758631) (2290988847762500000000) := by simp only [q11EdgeS005G003082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (2290988847762500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 2290988847762500000000 ≤ (1606054300234773758631 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G003082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G003082P03AtanPositive.lo = N3.frac (14926568056029158189328651854530605251506052933438683130449170862820411009506449142840215006014591084367571766544405680567713113975171307138121631831303607068375342259) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_48dbbcef224bc3f1
  have hBridge10 : q11EdgeS005G003082P03AtanPositive.hi = N3.frac (14926568056051361728407566905704171104714637340338405197263336094647311219008234829417410372778299194911592832541483530757092752060417581892442398624499803016844845901) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2e477c65574c7721
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (672260765105 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (14926568056029158189328651854530605251506052933438683130449170862820411009506449142840215006014591084367571766544405680567713113975171307138121631831303607068375342259 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5157593911382936471326752332492213578356699464097291277884278448467890661421809361484353096765336775989247619229411030109476111041754494382648679809671898934210985984 rfl
  have hInt13 : (14926568056029158189328651854530605251506052933438683130449170862820411009506449142840215006014591084367571766544405680567713113975171307138121631831303607068375342259 : Int) * 1099511627776 < ((672260765105 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19255455298510096525649644753624657297067884448462365925318972462352399264817138964612728224848377779721586428055964200502581886262679674301698712190328101065789014015 rfl
  have hBridge14 : (rdn q11EdgeS005G003082P03AtanPositive.lo) = N3.frac (672260765105) 1099511627776 := root129_rdn_cert (672260765105 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((672260765107 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (14926568056051361728407566905704171104714637340338405197263336094647311219008234829417410372778299194911592832541483530757092752060417581892442398624499803016844845901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5157594096535819110224085610076256389937050836367478615300479151271402962372692626517305561141573399160205093063511538236313518700681111725938256842432064244391346175 rfl
  have hInt17 : (14926568056051361728407566905704171104714637340338405197263336094647311219008234829417410372778299194911592832541483530757092752060417581892442398624499803016844845901 : Int) * 1099511627776 ≤ (672260765107 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19255455113357213886752311476040614485487533076192178587902771759548886963866255699579775760472141156550628954221863692375744478603753056958409135157567935755608653824 rfl
  have hBridge18 : (rup q11EdgeS005G003082P03AtanPositive.hi) = N3.frac (672260765107) 1099511627776 := root129_rup_cert (672260765107 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G003082P03AtanValue.lo = N3.frac (672260765105) (1099511627776) := by simp only [q11EdgeS005G003082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G003082P03AtanValue.hi = N3.frac (672260765107) (1099511627776) := by simp only [q11EdgeS005G003082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (672260765105 : Int) * 1099511627776 = (672260765105 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G003082P03AtanPositive.lo) = q11EdgeS005G003082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (672260765107 : Int) * 1099511627776 = (672260765107 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G003082P03AtanPositive.hi) = q11EdgeS005G003082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G003082P03 : EV := ⟨⟨((4920405471 : Rat) / 34359738368), ((39363243769 : Rat) / 274877906944)⟩, ⟨((170797733475 : Rat) / 549755813888), ((341595466951 : Rat) / 1099511627776)⟩, ⟨((672260765105 : Rat) / 1099511627776), ((672260765107 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G003082P03AtU_exact : edge q11EdgeS005G003082P03U q11EdgeS005G003082Y = q11EdgeS005G003082P03 := by
  refine q11Edge082_exact q11EdgeS005G003082P03U q11EdgeS005G003082Y q11EdgeS005G003082P03LogArgument q11EdgeS005G003082P03AtanArgument q11EdgeS005G003082P03LogValue q11EdgeS005G003082P03AtanValue q11EdgeS005G003082P03
    q11EdgeS005G003082P03LogArgument_exact q11EdgeS005G003082P03AtanArgument_exact q11EdgeS005G003082P03LogValue_exact q11EdgeS005G003082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G003082P03U = N3.frac (1606054300234773758631) (2050691047168764501250) := by simp only [q11EdgeS005G003082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G003082Y = N3.frac (1832791078210000000) (1640552837735011601) := by simp only [q11EdgeS005G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (2050691047168764501250 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 2050691047168764501250 ≤ (1606054300234773758631 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G003082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (1640552837735011601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 1640552837735011601 ≤ (1832791078210000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G003082P03LogValue.lo = N3.frac (170797733475) (274877906944) := by simp only [q11EdgeS005G003082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G003082P03LogValue.hi = N3.frac (341595466951) (549755813888) := by simp only [q11EdgeS005G003082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (170797733475 : Int) * (549755813888 : Int) = (170797733475 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P03LogValue.lo) = N3.frac (170797733475) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (341595466951 : Int) * (1099511627776 : Int) = (341595466951 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P03LogValue.hi) = N3.frac (341595466951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G003082P03AtanValue.lo = N3.frac (672260765105) (1099511627776) := by simp only [q11EdgeS005G003082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G003082P03AtanValue.hi = N3.frac (672260765107) (1099511627776) := by simp only [q11EdgeS005G003082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((170797733475 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-378958080413 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P03LogValue.lo) - (1 : Rat)) = N3.frac (-378958080413) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2050691047168764501250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1127379325669099126476096143360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1606054300234773758631 : Int) * (-378958080413 : Int) * (1127379325669099126476096143360000 : Int) = (-608627254656013838802148750794603 : Int) * 2050691047168764501250 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P03LogValue.lo) - (1 : Rat))) = N3.frac (-608627254656013838802148750794603) (1127379325669099126476096143360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1832791078210000000 : Int) * (672260765105 : Int) * (14092241570863739080951201792 : Int) = (9625886972774003858297265625 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G003082Y * q11EdgeS005G003082P03AtanValue.lo) = N3.frac (9625886972774003858297265625) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1127379325669099126476096143360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1127379325669099126476096143360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-608627254656013838802148750794603 : Int) * 14092241570863739080951201792 + (9625886972774003858297265625 : Int) * 1127379325669099126476096143360000) * (1127379325669099126476096143360000 : Int) = (161443703165906469861632499205397 : Int) * 1127379325669099126476096143360000 * 14092241570863739080951201792 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P03AtanValue.lo)) = N3.frac (161443703165906469861632499205397) (1127379325669099126476096143360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((341595466951 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-757916160825 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P03LogValue.hi) - (1 : Rat)) = N3.frac (-757916160825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2050691047168764501250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (90190346053527930118087691468800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1606054300234773758631 : Int) * (-757916160825 : Int) * (90190346053527930118087691468800 : Int) = (-48690180372416864932162509113223 : Int) * 2050691047168764501250 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P03LogValue.hi) - (1 : Rat))) = N3.frac (-48690180372416864932162509113223) (90190346053527930118087691468800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1640552837735011601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1832791078210000000 : Int) * (672260765107 : Int) * (14092241570863739080951201792 : Int) = (9625886972802641218894296875 : Int) * 1640552837735011601 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G003082Y * q11EdgeS005G003082P03AtanValue.hi) = N3.frac (9625886972802641218894296875) (14092241570863739080951201792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (90190346053527930118087691468800 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (14092241570863739080951201792 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (90190346053527930118087691468800 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-48690180372416864932162509113223 : Int) * 14092241570863739080951201792 + (9625886972802641218894296875 : Int) * 90190346053527930118087691468800) * (90190346053527930118087691468800 : Int) = (12915496253520038868760990886777 : Int) * 90190346053527930118087691468800 * 14092241570863739080951201792 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P03AtanValue.hi)) = N3.frac (12915496253520038868760990886777) (90190346053527930118087691468800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1127379325669099126476096143360000 : Nat) := by decide +kernel
  have hInt79 : (157452975072 : Int) * 1127379325669099126476096143360000 ≤ (161443703165906469861632499205397 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (161443703165906469861632499205397 : Int) * 1099511627776 < ((157452975072 : Int)+1) * 1127379325669099126476096143360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P03AtanValue.lo))) = N3.frac (157452975072) 1099511627776 := root129_rdn_cert (157452975072 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (90190346053527930118087691468800 : Nat) := by decide +kernel
  have hInt83 : ((157452975076 : Int)-1) * 90190346053527930118087691468800 < (12915496253520038868760990886777 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (12915496253520038868760990886777 : Int) * 1099511627776 ≤ (157452975076 : Int) * 90190346053527930118087691468800 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P03AtanValue.hi))) = N3.frac (157452975076) 1099511627776 := root129_rup_cert (157452975076 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G003082P03.g.lo = N3.frac (4920405471) (34359738368) := by simp only [q11EdgeS005G003082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (157452975072 : Int) * 34359738368 = (4920405471 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P03AtanValue.lo))) = q11EdgeS005G003082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G003082P03.g.hi = N3.frac (39363243769) (274877906944) := by simp only [q11EdgeS005G003082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (157452975076 : Int) * 274877906944 = (39363243769 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G003082Y * q11EdgeS005G003082P03AtanValue.hi))) = q11EdgeS005G003082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G003082P03.l.lo = N3.frac (170797733475) (549755813888) := by simp only [q11EdgeS005G003082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (170797733475 : Int) * 549755813888 = (170797733475 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P03LogValue.lo) = q11EdgeS005G003082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G003082P03.l.hi = N3.frac (341595466951) (1099511627776) := by simp only [q11EdgeS005G003082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (341595466951 : Int) * 1099511627776 = (341595466951 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G003082P03LogValue.hi) = q11EdgeS005G003082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G003082P03.a.lo = N3.frac (672260765105) (1099511627776) := by simp only [q11EdgeS005G003082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (672260765105 : Int) * 1099511627776 = (672260765105 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G003082P03AtanValue.lo = q11EdgeS005G003082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G003082P03.a.hi = N3.frac (672260765107) (1099511627776) := by simp only [q11EdgeS005G003082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (672260765107 : Int) * 1099511627776 = (672260765107 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G003082P03AtanValue.hi = q11EdgeS005G003082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G003082P03_exact : edge (q11EdgeS005G003082X - pinnedEdge 3) q11EdgeS005G003082Y = q11EdgeS005G003082P03 := by
  rw [q11EdgeS005G003082P03U_exact]
  exact q11EdgeS005G003082P03AtU_exact

end Li2Lean.P0.Q11Data
end
