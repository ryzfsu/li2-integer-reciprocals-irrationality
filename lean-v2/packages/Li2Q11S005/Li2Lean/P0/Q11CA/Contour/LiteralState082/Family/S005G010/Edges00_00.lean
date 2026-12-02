/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G010.Coordinates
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

def q11EdgeS005G010082P00U : Rat := ((8222780447503533380031 : Rat) / 11394851455513409845000)
def q11EdgeS005G010082P00LogArgument : Rat := ((235290320877135771513537499972519443469560961 : Rat) / 129842639693216074863882738618942924025000000)
def q11EdgeS005G010082P00AtanArgument : Rat := ((35907338198705385939 : Rat) / 56545784350000000000)
theorem q11EdgeS005G010082P00U_exact : q11EdgeS005G010082X - pinnedEdge 0 = q11EdgeS005G010082P00U := by
  have hBridge1 : q11EdgeS005G010082X = N3.frac (11071493311381885841281) (11394851455513409845000) := by simp only [q11EdgeS005G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((11071493311381885841281 : Int) * 32 - (8 : Int) * 11394851455513409845000) * (11394851455513409845000 : Int) = (8222780447503533380031 : Int) * 11394851455513409845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082X - pinnedEdge 0) = N3.frac (8222780447503533380031) (11394851455513409845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G010082P00U = N3.frac (8222780447503533380031) (11394851455513409845000) := by simp only [q11EdgeS005G010082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8222780447503533380031 : Int) * 11394851455513409845000 = (8222780447503533380031 : Int) * 11394851455513409845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G010082X - pinnedEdge 0) = q11EdgeS005G010082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G010082P00LogArgument_exact : q11EdgeS005G010082P00U ^ 2 + q11EdgeS005G010082Y ^ 2 = q11EdgeS005G010082P00LogArgument := by
  have hBridge1 : q11EdgeS005G010082P00U = N3.frac (8222780447503533380031) (11394851455513409845000) := by simp only [q11EdgeS005G010082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8222780447503533380031 : Int) * (8222780447503533380031 : Int) * (129842639693216074863882738618942924025000000 : Int) = (67614118287846408672714999972519443469560961 : Int) * 11394851455513409845000 * 11394851455513409845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P00U * q11EdgeS005G010082P00U) = N3.frac (67614118287846408672714999972519443469560961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P00U ^ 2) = (q11EdgeS005G010082P00U * q11EdgeS005G010082P00U) := pow_two q11EdgeS005G010082P00U
  have hBridge8 : (q11EdgeS005G010082P00U ^ 2) = N3.frac (67614118287846408672714999972519443469560961) (129842639693216074863882738618942924025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5193705587728642994555309544757716961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2589796923230000000 : Int) * (2589796923230000000 : Int) * (5193705587728642994555309544757716961 : Int) = (6707048103571574513632900000000000000 : Int) * 2278970291102681969 * 2278970291102681969 := by decide +kernel
  have hBridge14 : (q11EdgeS005G010082Y * q11EdgeS005G010082Y) = N3.frac (6707048103571574513632900000000000000) (5193705587728642994555309544757716961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G010082Y ^ 2) = (q11EdgeS005G010082Y * q11EdgeS005G010082Y) := pow_two q11EdgeS005G010082Y
  have hBridge16 : (q11EdgeS005G010082Y ^ 2) = N3.frac (6707048103571574513632900000000000000) (5193705587728642994555309544757716961) := hBridge15.trans hBridge14
  have hInt17 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5193705587728642994555309544757716961 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((67614118287846408672714999972519443469560961 : Int) * 5193705587728642994555309544757716961 + (6707048103571574513632900000000000000 : Int) * 129842639693216074863882738618942924025000000) * (129842639693216074863882738618942924025000000 : Int) = (235290320877135771513537499972519443469560961 : Int) * 129842639693216074863882738618942924025000000 * 5193705587728642994555309544757716961 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G010082P00U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = N3.frac (235290320877135771513537499972519443469560961) (129842639693216074863882738618942924025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082P00LogArgument = N3.frac (235290320877135771513537499972519443469560961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (235290320877135771513537499972519443469560961 : Int) * 129842639693216074863882738618942924025000000 = (235290320877135771513537499972519443469560961 : Int) * 129842639693216074863882738618942924025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G010082P00U ^ 2) + (q11EdgeS005G010082Y ^ 2)) = q11EdgeS005G010082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G010082P00AtanArgument_exact : q11EdgeS005G010082P00U / q11EdgeS005G010082Y = q11EdgeS005G010082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G010082P00U = N3.frac (8222780447503533380031) (11394851455513409845000) := by simp only [q11EdgeS005G010082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (56545784350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2589796923230000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8222780447503533380031 : Int) * 2278970291102681969 * (56545784350000000000 : Int) = (35907338198705385939 : Int) * 11394851455513409845000 * (2589796923230000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P00U / q11EdgeS005G010082Y) = N3.frac (35907338198705385939) (56545784350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G010082P00AtanArgument = N3.frac (35907338198705385939) (56545784350000000000) := by simp only [q11EdgeS005G010082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (56545784350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (56545784350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (35907338198705385939 : Int) * 56545784350000000000 = (35907338198705385939 : Int) * 56545784350000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P00U / q11EdgeS005G010082Y) = q11EdgeS005G010082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G010082P00LogK : Int := 1
def q11EdgeS005G010082P00LogDown : Rat := ((498111491569 : Rat) / 549755813888)
def q11EdgeS005G010082P00LogUp : Rat := ((996222983139 : Rat) / 1099511627776)
def q11EdgeS005G010082P00LogY : Rat := ((-51644322319 : Rat) / 1047867305457)
theorem q11EdgeS005G010082P00LogK_exact : logRed q11EdgeS005G010082P00LogArgument = q11EdgeS005G010082P00LogK := by
  have hBridge1 : q11EdgeS005G010082P00LogArgument = N3.frac (235290320877135771513537499972519443469560961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (129842639693216074863882738618942924025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-24612885882800033153660535118028826586215359 : Int) * 235290320877135771513537499972519443469560961 + (44601479381190661682164908791356151291111133 : Int) * 129842639693216074863882738618942924025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G010082P00LogArgument.num = (235290320877135771513537499972519443469560961 : Int) ∧ q11EdgeS005G010082P00LogArgument.den = (129842639693216074863882738618942924025000000 : Nat) := N3.canonical hInt2 (-24612885882800033153660535118028826586215359) (44601479381190661682164908791356151291111133) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 235290320877135771513537499972519443469560961 := by decide +kernel
  have hInt6 : (235290320877135771513537499972519443469560961 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 235290320877135771513537499972519443469560961 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 129842639693216074863882738618942924025000000 := by decide +kernel
  have hInt9 : (129842639693216074863882738618942924025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 129842639693216074863882738618942924025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (259685279386432149727765477237885848050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (235290320877135771513537499972519443469560961 : Int) * 1 * (259685279386432149727765477237885848050000000 : Int) = (235290320877135771513537499972519443469560961 : Int) * 129842639693216074863882738618942924025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P00LogArgument / pow2z (1 : Int)) = N3.frac (235290320877135771513537499972519443469560961) (259685279386432149727765477237885848050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (259685279386432149727765477237885848050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (235290320877135771513537499972519443469560961 : Int) * 3 ≤ (4 : Int) * 259685279386432149727765477237885848050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G010082P00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (259685279386432149727765477237885848050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 259685279386432149727765477237885848050000000 ≤ (235290320877135771513537499972519443469560961 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G010082P00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 146 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G010082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G010082P00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 235290320877135771513537499972519443469560961 : Int) - (Nat.log2 129842639693216074863882738618942924025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G010082P00LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G010082P00LogDown_exact : rdn (q11EdgeS005G010082P00LogArgument / pow2z q11EdgeS005G010082P00LogK) = q11EdgeS005G010082P00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G010082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P00LogArgument = N3.frac (235290320877135771513537499972519443469560961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259685279386432149727765477237885848050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (235290320877135771513537499972519443469560961 : Int) * 1 * (259685279386432149727765477237885848050000000 : Int) = (235290320877135771513537499972519443469560961 : Int) * 129842639693216074863882738618942924025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P00LogArgument / pow2z q11EdgeS005G010082P00LogK) = N3.frac (235290320877135771513537499972519443469560961) (259685279386432149727765477237885848050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259685279386432149727765477237885848050000000 : Nat) := by decide +kernel
  have hInt17 : (996222983138 : Int) * 259685279386432149727765477237885848050000000 ≤ (235290320877135771513537499972519443469560961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (235290320877135771513537499972519443469560961 : Int) * 1099511627776 < ((996222983138 : Int)+1) * 259685279386432149727765477237885848050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G010082P00LogArgument / pow2z q11EdgeS005G010082P00LogK)) = N3.frac (996222983138) 1099511627776 := root129_rdn_cert (996222983138 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P00LogDown = N3.frac (498111491569) (549755813888) := by simp only [q11EdgeS005G010082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (996222983138 : Int) * 549755813888 = (498111491569 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G010082P00LogArgument / pow2z q11EdgeS005G010082P00LogK)) = q11EdgeS005G010082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P00LogUp_exact : rup (q11EdgeS005G010082P00LogArgument / pow2z q11EdgeS005G010082P00LogK) = q11EdgeS005G010082P00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G010082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G010082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G010082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P00LogArgument = N3.frac (235290320877135771513537499972519443469560961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (129842639693216074863882738618942924025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (259685279386432149727765477237885848050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (235290320877135771513537499972519443469560961 : Int) * 1 * (259685279386432149727765477237885848050000000 : Int) = (235290320877135771513537499972519443469560961 : Int) * 129842639693216074863882738618942924025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P00LogArgument / pow2z q11EdgeS005G010082P00LogK) = N3.frac (235290320877135771513537499972519443469560961) (259685279386432149727765477237885848050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (259685279386432149727765477237885848050000000 : Nat) := by decide +kernel
  have hInt17 : ((996222983139 : Int)-1) * 259685279386432149727765477237885848050000000 < (235290320877135771513537499972519443469560961 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (235290320877135771513537499972519443469560961 : Int) * 1099511627776 ≤ (996222983139 : Int) * 259685279386432149727765477237885848050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G010082P00LogArgument / pow2z q11EdgeS005G010082P00LogK)) = N3.frac (996222983139) 1099511627776 := root129_rup_cert (996222983139 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G010082P00LogUp = N3.frac (996222983139) (1099511627776) := by simp only [q11EdgeS005G010082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (996222983139 : Int) * 1099511627776 = (996222983139 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G010082P00LogArgument / pow2z q11EdgeS005G010082P00LogK)) = q11EdgeS005G010082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G010082P00LogY_exact : logCoordinate q11EdgeS005G010082P00LogDown = q11EdgeS005G010082P00LogY := by
  have hBridge1 : q11EdgeS005G010082P00LogDown = N3.frac (498111491569) (549755813888) := by simp only [q11EdgeS005G010082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((498111491569 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-51644322319 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G010082P00LogDown - (1 : Rat)) = N3.frac (-51644322319) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((498111491569 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1047867305457 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G010082P00LogDown + (1 : Rat)) = N3.frac (1047867305457) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-51644322319 : Int) * 549755813888 * (1047867305457 : Int) = (-51644322319 : Int) * 549755813888 * (1047867305457 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G010082P00LogDown - (1 : Rat)) / (q11EdgeS005G010082P00LogDown + (1 : Rat))) = N3.frac (-51644322319) (1047867305457) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G010082P00LogDown = ((q11EdgeS005G010082P00LogDown - (1 : Rat)) / (q11EdgeS005G010082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G010082P00LogDown = N3.frac (-51644322319) (1047867305457) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G010082P00LogY = N3.frac (-51644322319) (1047867305457) := by simp only [q11EdgeS005G010082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-51644322319 : Int) * 1047867305457 = (-51644322319 : Int) * 1047867305457 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G010082P00LogDown = q11EdgeS005G010082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G010082P00LogH0 : Rat := ((9761916531253188397882521370489857402194329371455476305709198593554267504233185151269346537046650512580352643958569650036 : Rat) / 9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855)
def q11EdgeS005G010082P00LogH1 : Rat := ((2965396921921121853468284457654541526564198144066287241655304963885360548461106314537965603815221 : Rat) / 8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895)
def q11EdgeS005G010082P00LogH2 : Rat := ((1620847655799164203103203303670229318738234419013926228062158870357051296 : Rat) / 8090175090021376158939231073427773518544971146243836713702747867746685855)
def q11EdgeS005G010082P00LogH3 : Rat := ((210910712133482048847426443987117274323190490825 : Rat) / 1473585489165131819237342166707697888238888556979)
def q11EdgeS005G010082P00LogH4 : Rat := ((149410975463616666859348 : Rat) / 1342031643144761240196371)
def q11EdgeS005G010082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P00LogP1 : Rat := ((2667136027788761537761 : Rat) / 1098025889845713741978849)
def q11EdgeS005G010082P00LogP2 : Rat := ((7113614590728813357770712794545097428893121 : Rat) / 1205660854771471488466916318215389181286363364801)
def q11EdgeS005G010082P00LogP3 : Rat := ((18972977762736623877091453977607063711500382452047572472074642081 : Rat) / 1323846832912588826008237812015453848489177096658082371333176923813094049)
def q11EdgeS005G010082P00LogP4 : Rat := ((50603512545429862770980433730416375974035711894233622181580392433566039104783241120641 : Rat) / 1453618096728275263838515215449563150292381786508573969384347658997157347743787212662150605769601)
def q11EdgeS005G010082P00LogP5 : Rat := ((134966451442576565569589278846489253545973838209800049598025470476894616885203608455924153510205444078024801 : Rat) / 1596110304155897238005237376107041349237770949835590023424484160520809792122231668997934641362182994438247904094309169249)
def q11EdgeS005G010082P00LogP6 : Rat := ((359973885185298425522571369851071777040940216571910243485917906833823143779489971377513305619828330185125617824622359904256010561 : Rat) / 1752570437012691877292028032033633971121261475842162225456823074850496464223250078702169942011578527235603652411224855785376634371984386519214401)
theorem q11EdgeS005G010082P00LogH6_exact : hsum (q11EdgeS005G010082P00LogY ^ 2) 6 0 = q11EdgeS005G010082P00LogH6 := by
  have hBridge1 : q11EdgeS005G010082P00LogY = N3.frac (-51644322319) (1047867305457) := by simp only [q11EdgeS005G010082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-51644322319 : Int) * (-51644322319 : Int) * (1098025889845713741978849 : Int) = (2667136027788761537761 : Int) * 1047867305457 * 1047867305457 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) = N3.frac (2667136027788761537761) (1098025889845713741978849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P00LogY ^ 2) = (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) := pow_two q11EdgeS005G010082P00LogY
  have hBridge8 : (q11EdgeS005G010082P00LogY ^ 2) = N3.frac (2667136027788761537761) (1098025889845713741978849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G010082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G010082P00LogH5_exact : hsum (q11EdgeS005G010082P00LogY ^ 2) 5 1 = q11EdgeS005G010082P00LogH5 := by
  have hBridge1 : q11EdgeS005G010082P00LogY = N3.frac (-51644322319) (1047867305457) := by simp only [q11EdgeS005G010082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-51644322319 : Int) * (-51644322319 : Int) * (1098025889845713741978849 : Int) = (2667136027788761537761 : Int) * 1047867305457 * 1047867305457 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) = N3.frac (2667136027788761537761) (1098025889845713741978849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P00LogY ^ 2) = (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) := pow_two q11EdgeS005G010082P00LogY
  have hBridge8 : (q11EdgeS005G010082P00LogY ^ 2) = N3.frac (2667136027788761537761) (1098025889845713741978849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2667136027788761537761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1098025889845713741978849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH6)) = q11EdgeS005G010082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P00LogY ^ 2) 5 0 q11EdgeS005G010082P00LogH6 q11EdgeS005G010082P00LogH5 q11EdgeS005G010082P00LogH6_exact hBridge32
theorem q11EdgeS005G010082P00LogH4_exact : hsum (q11EdgeS005G010082P00LogY ^ 2) 4 2 = q11EdgeS005G010082P00LogH4 := by
  have hBridge1 : q11EdgeS005G010082P00LogY = N3.frac (-51644322319) (1047867305457) := by simp only [q11EdgeS005G010082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-51644322319 : Int) * (-51644322319 : Int) * (1098025889845713741978849 : Int) = (2667136027788761537761 : Int) * 1047867305457 * 1047867305457 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) = N3.frac (2667136027788761537761) (1098025889845713741978849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P00LogY ^ 2) = (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) := pow_two q11EdgeS005G010082P00LogY
  have hBridge8 : (q11EdgeS005G010082P00LogY ^ 2) = N3.frac (2667136027788761537761) (1098025889845713741978849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P00LogH4 = N3.frac (149410975463616666859348) (1342031643144761240196371) := by simp only [q11EdgeS005G010082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12078284788302851161767339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2667136027788761537761 : Int) * (1 : Int) * (12078284788302851161767339 : Int) = (2667136027788761537761 : Int) * 1098025889845713741978849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH5) = N3.frac (2667136027788761537761) (12078284788302851161767339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12078284788302851161767339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1342031643144761240196371 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12078284788302851161767339 + (2667136027788761537761 : Int) * 9) * (1342031643144761240196371 : Int) = (149410975463616666859348 : Int) * 9 * 12078284788302851161767339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH5)) = N3.frac (149410975463616666859348) (1342031643144761240196371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1342031643144761240196371 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1342031643144761240196371 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (149410975463616666859348 : Int) * 1342031643144761240196371 = (149410975463616666859348 : Int) * 1342031643144761240196371 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH5)) = q11EdgeS005G010082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P00LogY ^ 2) 4 1 q11EdgeS005G010082P00LogH5 q11EdgeS005G010082P00LogH4 q11EdgeS005G010082P00LogH5_exact hBridge32
theorem q11EdgeS005G010082P00LogH3_exact : hsum (q11EdgeS005G010082P00LogY ^ 2) 3 3 = q11EdgeS005G010082P00LogH3 := by
  have hBridge1 : q11EdgeS005G010082P00LogY = N3.frac (-51644322319) (1047867305457) := by simp only [q11EdgeS005G010082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-51644322319 : Int) * (-51644322319 : Int) * (1098025889845713741978849 : Int) = (2667136027788761537761 : Int) * 1047867305457 * 1047867305457 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) = N3.frac (2667136027788761537761) (1098025889845713741978849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P00LogY ^ 2) = (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) := pow_two q11EdgeS005G010082P00LogY
  have hBridge8 : (q11EdgeS005G010082P00LogY ^ 2) = N3.frac (2667136027788761537761) (1098025889845713741978849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P00LogH3 = N3.frac (210910712133482048847426443987117274323190490825) (1473585489165131819237342166707697888238888556979) := by simp only [q11EdgeS005G010082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P00LogH4 = N3.frac (149410975463616666859348) (1342031643144761240196371) := by simp only [q11EdgeS005G010082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1342031643144761240196371 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1473585489165131819237342166707697888238888556979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2667136027788761537761 : Int) * (149410975463616666859348 : Int) * (1473585489165131819237342166707697888238888556979 : Int) = (398499395606074670663277314589004574777839828 : Int) * 1098025889845713741978849 * 1342031643144761240196371 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH4) = N3.frac (398499395606074670663277314589004574777839828) (1473585489165131819237342166707697888238888556979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1473585489165131819237342166707697888238888556979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1473585489165131819237342166707697888238888556979 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1473585489165131819237342166707697888238888556979 + (398499395606074670663277314589004574777839828 : Int) * 7) * (1473585489165131819237342166707697888238888556979 : Int) = (210910712133482048847426443987117274323190490825 : Int) * 7 * 1473585489165131819237342166707697888238888556979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH4)) = N3.frac (210910712133482048847426443987117274323190490825) (1473585489165131819237342166707697888238888556979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1473585489165131819237342166707697888238888556979 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1473585489165131819237342166707697888238888556979 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (210910712133482048847426443987117274323190490825 : Int) * 1473585489165131819237342166707697888238888556979 = (210910712133482048847426443987117274323190490825 : Int) * 1473585489165131819237342166707697888238888556979 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH4)) = q11EdgeS005G010082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P00LogY ^ 2) 3 2 q11EdgeS005G010082P00LogH4 q11EdgeS005G010082P00LogH3 q11EdgeS005G010082P00LogH4_exact hBridge32
theorem q11EdgeS005G010082P00LogH2_exact : hsum (q11EdgeS005G010082P00LogY ^ 2) 2 4 = q11EdgeS005G010082P00LogH2 := by
  have hBridge1 : q11EdgeS005G010082P00LogY = N3.frac (-51644322319) (1047867305457) := by simp only [q11EdgeS005G010082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-51644322319 : Int) * (-51644322319 : Int) * (1098025889845713741978849 : Int) = (2667136027788761537761 : Int) * 1047867305457 * 1047867305457 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) = N3.frac (2667136027788761537761) (1098025889845713741978849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P00LogY ^ 2) = (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) := pow_two q11EdgeS005G010082P00LogY
  have hBridge8 : (q11EdgeS005G010082P00LogY ^ 2) = N3.frac (2667136027788761537761) (1098025889845713741978849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P00LogH2 = N3.frac (1620847655799164203103203303670229318738234419013926228062158870357051296) (8090175090021376158939231073427773518544971146243836713702747867746685855) := by simp only [q11EdgeS005G010082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P00LogH3 = N3.frac (210910712133482048847426443987117274323190490825) (1473585489165131819237342166707697888238888556979) := by simp only [q11EdgeS005G010082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1473585489165131819237342166707697888238888556979 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1618035018004275231787846214685554703708994229248767342740549573549337171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2667136027788761537761 : Int) * (210910712133482048847426443987117274323190490825 : Int) * (1618035018004275231787846214685554703708994229248767342740549573549337171 : Int) = (562527558977794263071417796934923005848037953031777064321859361542825 : Int) * 1098025889845713741978849 * 1473585489165131819237342166707697888238888556979 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH3) = N3.frac (562527558977794263071417796934923005848037953031777064321859361542825) (1618035018004275231787846214685554703708994229248767342740549573549337171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1618035018004275231787846214685554703708994229248767342740549573549337171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8090175090021376158939231073427773518544971146243836713702747867746685855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1618035018004275231787846214685554703708994229248767342740549573549337171 + (562527558977794263071417796934923005848037953031777064321859361542825 : Int) * 5) * (8090175090021376158939231073427773518544971146243836713702747867746685855 : Int) = (1620847655799164203103203303670229318738234419013926228062158870357051296 : Int) * 5 * 1618035018004275231787846214685554703708994229248767342740549573549337171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH3)) = N3.frac (1620847655799164203103203303670229318738234419013926228062158870357051296) (8090175090021376158939231073427773518544971146243836713702747867746685855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8090175090021376158939231073427773518544971146243836713702747867746685855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8090175090021376158939231073427773518544971146243836713702747867746685855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1620847655799164203103203303670229318738234419013926228062158870357051296 : Int) * 8090175090021376158939231073427773518544971146243836713702747867746685855 = (1620847655799164203103203303670229318738234419013926228062158870357051296 : Int) * 8090175090021376158939231073427773518544971146243836713702747867746685855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH3)) = q11EdgeS005G010082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P00LogY ^ 2) 2 3 q11EdgeS005G010082P00LogH3 q11EdgeS005G010082P00LogH2 q11EdgeS005G010082P00LogH3_exact hBridge32
theorem q11EdgeS005G010082P00LogH1_exact : hsum (q11EdgeS005G010082P00LogY ^ 2) 1 5 = q11EdgeS005G010082P00LogH1 := by
  have hBridge1 : q11EdgeS005G010082P00LogY = N3.frac (-51644322319) (1047867305457) := by simp only [q11EdgeS005G010082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-51644322319 : Int) * (-51644322319 : Int) * (1098025889845713741978849 : Int) = (2667136027788761537761 : Int) * 1047867305457 * 1047867305457 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) = N3.frac (2667136027788761537761) (1098025889845713741978849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P00LogY ^ 2) = (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) := pow_two q11EdgeS005G010082P00LogY
  have hBridge8 : (q11EdgeS005G010082P00LogY ^ 2) = N3.frac (2667136027788761537761) (1098025889845713741978849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P00LogH1 = N3.frac (2965396921921121853468284457654541526564198144066287241655304963885360548461106314537965603815221) (8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895) := by simp only [q11EdgeS005G010082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P00LogH2 = N3.frac (1620847655799164203103203303670229318738234419013926228062158870357051296) (8090175090021376158939231073427773518544971146243836713702747867746685855) := by simp only [q11EdgeS005G010082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8090175090021376158939231073427773518544971146243836713702747867746685855 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2667136027788761537761 : Int) * (1620847655799164203103203303670229318738234419013926228062158870357051296 : Int) * (8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895 : Int) = (4323021178338908612049759516542516709346356734006933650152325187447432686724955411362517988256 : Int) * 1098025889845713741978849 * 8090175090021376158939231073427773518544971146243836713702747867746685855 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH2) = N3.frac (4323021178338908612049759516542516709346356734006933650152325187447432686724955411362517988256) (8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895 + (4323021178338908612049759516542516709346356734006933650152325187447432686724955411362517988256 : Int) * 3) * (8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895 : Int) = (2965396921921121853468284457654541526564198144066287241655304963885360548461106314537965603815221 : Int) * 3 * 8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH2)) = N3.frac (2965396921921121853468284457654541526564198144066287241655304963885360548461106314537965603815221) (8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2965396921921121853468284457654541526564198144066287241655304963885360548461106314537965603815221 : Int) * 8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895 = (2965396921921121853468284457654541526564198144066287241655304963885360548461106314537965603815221 : Int) * 8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH2)) = q11EdgeS005G010082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P00LogY ^ 2) 1 4 q11EdgeS005G010082P00LogH2 q11EdgeS005G010082P00LogH1 q11EdgeS005G010082P00LogH2_exact hBridge32
theorem q11EdgeS005G010082P00LogH0_exact : hsum (q11EdgeS005G010082P00LogY ^ 2) 0 6 = q11EdgeS005G010082P00LogH0 := by
  have hBridge1 : q11EdgeS005G010082P00LogY = N3.frac (-51644322319) (1047867305457) := by simp only [q11EdgeS005G010082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-51644322319 : Int) * (-51644322319 : Int) * (1098025889845713741978849 : Int) = (2667136027788761537761 : Int) * 1047867305457 * 1047867305457 := by decide +kernel
  have hBridge6 : (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) = N3.frac (2667136027788761537761) (1098025889845713741978849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P00LogY ^ 2) = (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) := pow_two q11EdgeS005G010082P00LogY
  have hBridge8 : (q11EdgeS005G010082P00LogY ^ 2) = N3.frac (2667136027788761537761) (1098025889845713741978849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G010082P00LogH0 = N3.frac (9761916531253188397882521370489857402194329371455476305709198593554267504233185151269346537046650512580352643958569650036) (9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855) := by simp only [q11EdgeS005G010082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G010082P00LogH1 = N3.frac (2965396921921121853468284457654541526564198144066287241655304963885360548461106314537965603815221) (8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895) := by simp only [q11EdgeS005G010082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2667136027788761537761 : Int) * (2965396921921121853468284457654541526564198144066287241655304963885360548461106314537965603815221 : Int) * (9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855 : Int) = (7909116967149721183848516502382490185729122460203940337350945927096552375102729615301506499976657679948785604458060181 : Int) * 1098025889845713741978849 * 8883221702228348834568704094413997029564555361996840924015457916093739347323144077379809257480895 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH1) = N3.frac (7909116967149721183848516502382490185729122460203940337350945927096552375102729615301506499976657679948785604458060181) (9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855 + (7909116967149721183848516502382490185729122460203940337350945927096552375102729615301506499976657679948785604458060181 : Int) * 1) * (9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855 : Int) = (9761916531253188397882521370489857402194329371455476305709198593554267504233185151269346537046650512580352643958569650036 : Int) * 1 * 9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH1)) = N3.frac (9761916531253188397882521370489857402194329371455476305709198593554267504233185151269346537046650512580352643958569650036) (9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9761916531253188397882521370489857402194329371455476305709198593554267504233185151269346537046650512580352643958569650036 : Int) * 9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855 = (9761916531253188397882521370489857402194329371455476305709198593554267504233185151269346537046650512580352643958569650036 : Int) * 9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G010082P00LogY ^ 2) * q11EdgeS005G010082P00LogH1)) = q11EdgeS005G010082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G010082P00LogY ^ 2) 0 5 q11EdgeS005G010082P00LogH1 q11EdgeS005G010082P00LogH0 q11EdgeS005G010082P00LogH1_exact hBridge32
theorem q11EdgeS005G010082P00LogP0_exact : (q11EdgeS005G010082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P00LogP0 := by
  have hBridge1 : q11EdgeS005G010082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G010082P00LogP1_exact : (q11EdgeS005G010082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P00LogP1 := by
  have hBridge1 : q11EdgeS005G010082P00LogP1 = N3.frac (2667136027788761537761) (1098025889845713741978849) := by simp only [q11EdgeS005G010082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P00LogY = N3.frac (-51644322319) (1047867305457) := by simp only [q11EdgeS005G010082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-51644322319 : Int) * (-51644322319 : Int) * (1098025889845713741978849 : Int) = (2667136027788761537761 : Int) * 1047867305457 * 1047867305457 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) = N3.frac (2667136027788761537761) (1098025889845713741978849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P00LogY ^ 2) = (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) := pow_two q11EdgeS005G010082P00LogY
  have hBridge10 : (q11EdgeS005G010082P00LogY ^ 2) = N3.frac (2667136027788761537761) (1098025889845713741978849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2667136027788761537761 : Int) * (1098025889845713741978849 : Int) = (2667136027788761537761 : Int) * 1 * 1098025889845713741978849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P00LogP0 * (q11EdgeS005G010082P00LogY ^ 2)) = N3.frac (2667136027788761537761) (1098025889845713741978849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2667136027788761537761 : Int) * 1098025889845713741978849 = (2667136027788761537761 : Int) * 1098025889845713741978849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P00LogP0 * (q11EdgeS005G010082P00LogY ^ 2)) = q11EdgeS005G010082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P00LogY ^ 2) 0 q11EdgeS005G010082P00LogP0 q11EdgeS005G010082P00LogP1 q11EdgeS005G010082P00LogP0_exact hBridge19
theorem q11EdgeS005G010082P00LogP2_exact : (q11EdgeS005G010082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P00LogP2 := by
  have hBridge1 : q11EdgeS005G010082P00LogP2 = N3.frac (7113614590728813357770712794545097428893121) (1205660854771471488466916318215389181286363364801) := by simp only [q11EdgeS005G010082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P00LogP1 = N3.frac (2667136027788761537761) (1098025889845713741978849) := by simp only [q11EdgeS005G010082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P00LogY = N3.frac (-51644322319) (1047867305457) := by simp only [q11EdgeS005G010082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-51644322319 : Int) * (-51644322319 : Int) * (1098025889845713741978849 : Int) = (2667136027788761537761 : Int) * 1047867305457 * 1047867305457 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) = N3.frac (2667136027788761537761) (1098025889845713741978849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P00LogY ^ 2) = (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) := pow_two q11EdgeS005G010082P00LogY
  have hBridge10 : (q11EdgeS005G010082P00LogY ^ 2) = N3.frac (2667136027788761537761) (1098025889845713741978849) := hBridge9.trans hBridge8
  have hInt11 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1205660854771471488466916318215389181286363364801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2667136027788761537761 : Int) * (2667136027788761537761 : Int) * (1205660854771471488466916318215389181286363364801 : Int) = (7113614590728813357770712794545097428893121 : Int) * 1098025889845713741978849 * 1098025889845713741978849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P00LogP1 * (q11EdgeS005G010082P00LogY ^ 2)) = N3.frac (7113614590728813357770712794545097428893121) (1205660854771471488466916318215389181286363364801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1205660854771471488466916318215389181286363364801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1205660854771471488466916318215389181286363364801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7113614590728813357770712794545097428893121 : Int) * 1205660854771471488466916318215389181286363364801 = (7113614590728813357770712794545097428893121 : Int) * 1205660854771471488466916318215389181286363364801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P00LogP1 * (q11EdgeS005G010082P00LogY ^ 2)) = q11EdgeS005G010082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P00LogY ^ 2) 1 q11EdgeS005G010082P00LogP1 q11EdgeS005G010082P00LogP2 q11EdgeS005G010082P00LogP1_exact hBridge19
theorem q11EdgeS005G010082P00LogP3_exact : (q11EdgeS005G010082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P00LogP3 := by
  have hBridge1 : q11EdgeS005G010082P00LogP3 = N3.frac (18972977762736623877091453977607063711500382452047572472074642081) (1323846832912588826008237812015453848489177096658082371333176923813094049) := by simp only [q11EdgeS005G010082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P00LogP2 = N3.frac (7113614590728813357770712794545097428893121) (1205660854771471488466916318215389181286363364801) := by simp only [q11EdgeS005G010082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P00LogY = N3.frac (-51644322319) (1047867305457) := by simp only [q11EdgeS005G010082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-51644322319 : Int) * (-51644322319 : Int) * (1098025889845713741978849 : Int) = (2667136027788761537761 : Int) * 1047867305457 * 1047867305457 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) = N3.frac (2667136027788761537761) (1098025889845713741978849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P00LogY ^ 2) = (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) := pow_two q11EdgeS005G010082P00LogY
  have hBridge10 : (q11EdgeS005G010082P00LogY ^ 2) = N3.frac (2667136027788761537761) (1098025889845713741978849) := hBridge9.trans hBridge8
  have hInt11 : (1205660854771471488466916318215389181286363364801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1323846832912588826008237812015453848489177096658082371333176923813094049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7113614590728813357770712794545097428893121 : Int) * (2667136027788761537761 : Int) * (1323846832912588826008237812015453848489177096658082371333176923813094049 : Int) = (18972977762736623877091453977607063711500382452047572472074642081 : Int) * 1205660854771471488466916318215389181286363364801 * 1098025889845713741978849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P00LogP2 * (q11EdgeS005G010082P00LogY ^ 2)) = N3.frac (18972977762736623877091453977607063711500382452047572472074642081) (1323846832912588826008237812015453848489177096658082371333176923813094049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1323846832912588826008237812015453848489177096658082371333176923813094049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1323846832912588826008237812015453848489177096658082371333176923813094049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18972977762736623877091453977607063711500382452047572472074642081 : Int) * 1323846832912588826008237812015453848489177096658082371333176923813094049 = (18972977762736623877091453977607063711500382452047572472074642081 : Int) * 1323846832912588826008237812015453848489177096658082371333176923813094049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P00LogP2 * (q11EdgeS005G010082P00LogY ^ 2)) = q11EdgeS005G010082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P00LogY ^ 2) 2 q11EdgeS005G010082P00LogP2 q11EdgeS005G010082P00LogP3 q11EdgeS005G010082P00LogP2_exact hBridge19
theorem q11EdgeS005G010082P00LogP4_exact : (q11EdgeS005G010082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P00LogP4 := by
  have hBridge1 : q11EdgeS005G010082P00LogP4 = N3.frac (50603512545429862770980433730416375974035711894233622181580392433566039104783241120641) (1453618096728275263838515215449563150292381786508573969384347658997157347743787212662150605769601) := by simp only [q11EdgeS005G010082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P00LogP3 = N3.frac (18972977762736623877091453977607063711500382452047572472074642081) (1323846832912588826008237812015453848489177096658082371333176923813094049) := by simp only [q11EdgeS005G010082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P00LogY = N3.frac (-51644322319) (1047867305457) := by simp only [q11EdgeS005G010082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-51644322319 : Int) * (-51644322319 : Int) * (1098025889845713741978849 : Int) = (2667136027788761537761 : Int) * 1047867305457 * 1047867305457 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) = N3.frac (2667136027788761537761) (1098025889845713741978849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P00LogY ^ 2) = (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) := pow_two q11EdgeS005G010082P00LogY
  have hBridge10 : (q11EdgeS005G010082P00LogY ^ 2) = N3.frac (2667136027788761537761) (1098025889845713741978849) := hBridge9.trans hBridge8
  have hInt11 : (1323846832912588826008237812015453848489177096658082371333176923813094049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1453618096728275263838515215449563150292381786508573969384347658997157347743787212662150605769601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18972977762736623877091453977607063711500382452047572472074642081 : Int) * (2667136027788761537761 : Int) * (1453618096728275263838515215449563150292381786508573969384347658997157347743787212662150605769601 : Int) = (50603512545429862770980433730416375974035711894233622181580392433566039104783241120641 : Int) * 1323846832912588826008237812015453848489177096658082371333176923813094049 * 1098025889845713741978849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P00LogP3 * (q11EdgeS005G010082P00LogY ^ 2)) = N3.frac (50603512545429862770980433730416375974035711894233622181580392433566039104783241120641) (1453618096728275263838515215449563150292381786508573969384347658997157347743787212662150605769601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1453618096728275263838515215449563150292381786508573969384347658997157347743787212662150605769601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1453618096728275263838515215449563150292381786508573969384347658997157347743787212662150605769601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50603512545429862770980433730416375974035711894233622181580392433566039104783241120641 : Int) * 1453618096728275263838515215449563150292381786508573969384347658997157347743787212662150605769601 = (50603512545429862770980433730416375974035711894233622181580392433566039104783241120641 : Int) * 1453618096728275263838515215449563150292381786508573969384347658997157347743787212662150605769601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P00LogP3 * (q11EdgeS005G010082P00LogY ^ 2)) = q11EdgeS005G010082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P00LogY ^ 2) 3 q11EdgeS005G010082P00LogP3 q11EdgeS005G010082P00LogP4 q11EdgeS005G010082P00LogP3_exact hBridge19
theorem q11EdgeS005G010082P00LogP5_exact : (q11EdgeS005G010082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P00LogP5 := by
  have hBridge1 : q11EdgeS005G010082P00LogP5 = N3.frac (134966451442576565569589278846489253545973838209800049598025470476894616885203608455924153510205444078024801) (1596110304155897238005237376107041349237770949835590023424484160520809792122231668997934641362182994438247904094309169249) := by simp only [q11EdgeS005G010082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P00LogP4 = N3.frac (50603512545429862770980433730416375974035711894233622181580392433566039104783241120641) (1453618096728275263838515215449563150292381786508573969384347658997157347743787212662150605769601) := by simp only [q11EdgeS005G010082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P00LogY = N3.frac (-51644322319) (1047867305457) := by simp only [q11EdgeS005G010082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-51644322319 : Int) * (-51644322319 : Int) * (1098025889845713741978849 : Int) = (2667136027788761537761 : Int) * 1047867305457 * 1047867305457 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) = N3.frac (2667136027788761537761) (1098025889845713741978849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P00LogY ^ 2) = (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) := pow_two q11EdgeS005G010082P00LogY
  have hBridge10 : (q11EdgeS005G010082P00LogY ^ 2) = N3.frac (2667136027788761537761) (1098025889845713741978849) := hBridge9.trans hBridge8
  have hInt11 : (1453618096728275263838515215449563150292381786508573969384347658997157347743787212662150605769601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1596110304155897238005237376107041349237770949835590023424484160520809792122231668997934641362182994438247904094309169249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (50603512545429862770980433730416375974035711894233622181580392433566039104783241120641 : Int) * (2667136027788761537761 : Int) * (1596110304155897238005237376107041349237770949835590023424484160520809792122231668997934641362182994438247904094309169249 : Int) = (134966451442576565569589278846489253545973838209800049598025470476894616885203608455924153510205444078024801 : Int) * 1453618096728275263838515215449563150292381786508573969384347658997157347743787212662150605769601 * 1098025889845713741978849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P00LogP4 * (q11EdgeS005G010082P00LogY ^ 2)) = N3.frac (134966451442576565569589278846489253545973838209800049598025470476894616885203608455924153510205444078024801) (1596110304155897238005237376107041349237770949835590023424484160520809792122231668997934641362182994438247904094309169249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1596110304155897238005237376107041349237770949835590023424484160520809792122231668997934641362182994438247904094309169249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1596110304155897238005237376107041349237770949835590023424484160520809792122231668997934641362182994438247904094309169249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (134966451442576565569589278846489253545973838209800049598025470476894616885203608455924153510205444078024801 : Int) * 1596110304155897238005237376107041349237770949835590023424484160520809792122231668997934641362182994438247904094309169249 = (134966451442576565569589278846489253545973838209800049598025470476894616885203608455924153510205444078024801 : Int) * 1596110304155897238005237376107041349237770949835590023424484160520809792122231668997934641362182994438247904094309169249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P00LogP4 * (q11EdgeS005G010082P00LogY ^ 2)) = q11EdgeS005G010082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P00LogY ^ 2) 4 q11EdgeS005G010082P00LogP4 q11EdgeS005G010082P00LogP5 q11EdgeS005G010082P00LogP4_exact hBridge19
theorem q11EdgeS005G010082P00LogP6_exact : (q11EdgeS005G010082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P00LogP6 := by
  have hBridge1 : q11EdgeS005G010082P00LogP6 = N3.frac (359973885185298425522571369851071777040940216571910243485917906833823143779489971377513305619828330185125617824622359904256010561) (1752570437012691877292028032033633971121261475842162225456823074850496464223250078702169942011578527235603652411224855785376634371984386519214401) := by simp only [q11EdgeS005G010082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082P00LogP5 = N3.frac (134966451442576565569589278846489253545973838209800049598025470476894616885203608455924153510205444078024801) (1596110304155897238005237376107041349237770949835590023424484160520809792122231668997934641362182994438247904094309169249) := by simp only [q11EdgeS005G010082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P00LogY = N3.frac (-51644322319) (1047867305457) := by simp only [q11EdgeS005G010082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-51644322319 : Int) * (-51644322319 : Int) * (1098025889845713741978849 : Int) = (2667136027788761537761 : Int) * 1047867305457 * 1047867305457 := by decide +kernel
  have hBridge8 : (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) = N3.frac (2667136027788761537761) (1098025889845713741978849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P00LogY ^ 2) = (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) := pow_two q11EdgeS005G010082P00LogY
  have hBridge10 : (q11EdgeS005G010082P00LogY ^ 2) = N3.frac (2667136027788761537761) (1098025889845713741978849) := hBridge9.trans hBridge8
  have hInt11 : (1596110304155897238005237376107041349237770949835590023424484160520809792122231668997934641362182994438247904094309169249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1752570437012691877292028032033633971121261475842162225456823074850496464223250078702169942011578527235603652411224855785376634371984386519214401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (134966451442576565569589278846489253545973838209800049598025470476894616885203608455924153510205444078024801 : Int) * (2667136027788761537761 : Int) * (1752570437012691877292028032033633971121261475842162225456823074850496464223250078702169942011578527235603652411224855785376634371984386519214401 : Int) = (359973885185298425522571369851071777040940216571910243485917906833823143779489971377513305619828330185125617824622359904256010561 : Int) * 1596110304155897238005237376107041349237770949835590023424484160520809792122231668997934641362182994438247904094309169249 * 1098025889845713741978849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G010082P00LogP5 * (q11EdgeS005G010082P00LogY ^ 2)) = N3.frac (359973885185298425522571369851071777040940216571910243485917906833823143779489971377513305619828330185125617824622359904256010561) (1752570437012691877292028032033633971121261475842162225456823074850496464223250078702169942011578527235603652411224855785376634371984386519214401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1752570437012691877292028032033633971121261475842162225456823074850496464223250078702169942011578527235603652411224855785376634371984386519214401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1752570437012691877292028032033633971121261475842162225456823074850496464223250078702169942011578527235603652411224855785376634371984386519214401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (359973885185298425522571369851071777040940216571910243485917906833823143779489971377513305619828330185125617824622359904256010561 : Int) * 1752570437012691877292028032033633971121261475842162225456823074850496464223250078702169942011578527235603652411224855785376634371984386519214401 = (359973885185298425522571369851071777040940216571910243485917906833823143779489971377513305619828330185125617824622359904256010561 : Int) * 1752570437012691877292028032033633971121261475842162225456823074850496464223250078702169942011578527235603652411224855785376634371984386519214401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G010082P00LogP5 * (q11EdgeS005G010082P00LogY ^ 2)) = q11EdgeS005G010082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P00LogY ^ 2) 5 q11EdgeS005G010082P00LogP5 q11EdgeS005G010082P00LogP6 q11EdgeS005G010082P00LogP5_exact hBridge19
def q11EdgeS005G010082P00LogPositive : QI := ⟨((653656261141 : Rat) / 1099511627776), ((653656261143 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082P00LogPositive_exact : logPos q11EdgeS005G010082P00LogArgument q11EdgeS005G010082P00LogK = q11EdgeS005G010082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G010082P00LogArgument q11EdgeS005G010082P00LogK q11EdgeS005G010082P00LogDown q11EdgeS005G010082P00LogUp q11EdgeS005G010082P00LogY q11EdgeS005G010082P00LogH0 q11EdgeS005G010082P00LogP6 q11EdgeS005G010082P00LogPositive
    q11EdgeS005G010082P00LogDown_exact q11EdgeS005G010082P00LogUp_exact q11EdgeS005G010082P00LogY_exact q11EdgeS005G010082P00LogH0_exact q11EdgeS005G010082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P00LogDown = N3.frac (498111491569) (549755813888) := by simp only [q11EdgeS005G010082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P00LogUp = N3.frac (996222983139) (1099511627776) := by simp only [q11EdgeS005G010082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P00LogY = N3.frac (-51644322319) (1047867305457) := by simp only [q11EdgeS005G010082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G010082P00LogH0 = N3.frac (9761916531253188397882521370489857402194329371455476305709198593554267504233185151269346537046650512580352643958569650036) (9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855) := by simp only [q11EdgeS005G010082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082P00LogP6 = N3.frac (359973885185298425522571369851071777040940216571910243485917906833823143779489971377513305619828330185125617824622359904256010561) (1752570437012691877292028032033633971121261475842162225456823074850496464223250078702169942011578527235603652411224855785376634371984386519214401) := by simp only [q11EdgeS005G010082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (498111491569 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G010082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1047867305457 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-51644322319 : Int) * 1 < (0 : Int) * 1047867305457 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G010082P00LogY) = N3.frac (51644322319) (1047867305457) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51644322319) (1047867305457))
  have hInt18 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10220905466615511235606724295835807334073840114524935325034012788364607645063430694645641475203484388008277186154609210598453187338735 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-51644322319 : Int) * (9761916531253188397882521370489857402194329371455476305709198593554267504233185151269346537046650512580352643958569650036 : Int) * (10220905466615511235606724295835807334073840114524935325034012788364607645063430694645641475203484388008277186154609210598453187338735 : Int) = (-504147563791214098616676150753983810599271963933495296489713232048698066806566310888158904543743693411046296331280219088670213953484 : Int) * 1047867305457 * 9754007414286038676698672853987474912008600248995272365371847647627170951858082421654045030546673854900403858354111589855 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogH0) = N3.frac (-504147563791214098616676150753983810599271963933495296489713232048698066806566310888158904543743693411046296331280219088670213953484) (10220905466615511235606724295835807334073840114524935325034012788364607645063430694645641475203484388008277186154609210598453187338735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (10220905466615511235606724295835807334073840114524935325034012788364607645063430694645641475203484388008277186154609210598453187338735 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10220905466615511235606724295835807334073840114524935325034012788364607645063430694645641475203484388008277186154609210598453187338735 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-504147563791214098616676150753983810599271963933495296489713232048698066806566310888158904543743693411046296331280219088670213953484 : Int) * (10220905466615511235606724295835807334073840114524935325034012788364607645063430694645641475203484388008277186154609210598453187338735 : Int) = (-1008295127582428197233352301507967621198543927866990592979426464097396133613132621776317809087487386822092592662560438177340427906968 : Int) * 1 * 10220905466615511235606724295835807334073840114524935325034012788364607645063430694645641475203484388008277186154609210598453187338735 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogH0)) = N3.frac (-1008295127582428197233352301507967621198543927866990592979426464097396133613132621776317809087487386822092592662560438177340427906968) (10220905466615511235606724295835807334073840114524935325034012788364607645063430694645641475203484388008277186154609210598453187338735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1752570437012691877292028032033633971121261475842162225456823074850496464223250078702169942011578527235603652411224855785376634371984386519214401 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1836461261456086377968188299833994509314654815693465631022111726339171153084322862460706000754570733629532486246977810532766031363258768511964389732340286257 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51644322319 : Int) * (359973885185298425522571369851071777040940216571910243485917906833823143779489971377513305619828330185125617824622359904256010561 : Int) * (1836461261456086377968188299833994509314654815693465631022111726339171153084322862460706000754570733629532486246977810532766031363258768511964389732340286257 : Int) = (18590607352932250927890891834270109881106420603449397856124514518099775208389859943248381584141568361528184346438808769349819389305352010959 : Int) * 1047867305457 * 1752570437012691877292028032033633971121261475842162225456823074850496464223250078702169942011578527235603652411224855785376634371984386519214401 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G010082P00LogY) * q11EdgeS005G010082P00LogP6) = N3.frac (18590607352932250927890891834270109881106420603449397856124514518099775208389859943248381584141568361528184346438808769349819389305352010959) (1836461261456086377968188299833994509314654815693465631022111726339171153084322862460706000754570733629532486246977810532766031363258768511964389732340286257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1047867305457 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-51644322319 : Int) * (-51644322319 : Int) * (1098025889845713741978849 : Int) = (2667136027788761537761 : Int) * 1047867305457 * 1047867305457 := by decide +kernel
  have hBridge37 : (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) = N3.frac (2667136027788761537761) (1098025889845713741978849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G010082P00LogY ^ 2) = (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogY) := pow_two q11EdgeS005G010082P00LogY
  have hBridge39 : (q11EdgeS005G010082P00LogY ^ 2) = N3.frac (2667136027788761537761) (1098025889845713741978849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1098025889845713741978849 - (2667136027788761537761 : Int) * 1) * (1098025889845713741978849 : Int) = (1095358753817924980441088 : Int) * 1 * 1098025889845713741978849 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G010082P00LogY ^ 2)) = N3.frac (1095358753817924980441088) (1098025889845713741978849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1836461261456086377968188299833994509314654815693465631022111726339171153084322862460706000754570733629532486246977810532766031363258768511964389732340286257 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1098025889845713741978849 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1832000444967728196223097263958196145902713157977765551298652003400541883489122393211190144869675819725981207450923389138741171815784878776397988697718390784 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1095358753817924980441088 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (18590607352932250927890891834270109881106420603449397856124514518099775208389859943248381584141568361528184346438808769349819389305352010959 : Int) * 1098025889845713741978849 * (1832000444967728196223097263958196145902713157977765551298652003400541883489122393211190144869675819725981207450923389138741171815784878776397988697718390784 : Int) = (18590607352932250927890891834270109881106420603449397856124514518099775208389859943248381584141568361528184346438808769349819389305352010959 : Int) * 1836461261456086377968188299833994509314654815693465631022111726339171153084322862460706000754570733629532486246977810532766031363258768511964389732340286257 * (1095358753817924980441088 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G010082P00LogY) * q11EdgeS005G010082P00LogP6) / ((1 : Rat) - (q11EdgeS005G010082P00LogY ^ 2))) = N3.frac (18590607352932250927890891834270109881106420603449397856124514518099775208389859943248381584141568361528184346438808769349819389305352010959) (1832000444967728196223097263958196145902713157977765551298652003400541883489122393211190144869675819725981207450923389138741171815784878776397988697718390784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1832000444967728196223097263958196145902713157977765551298652003400541883489122393211190144869675819725981207450923389138741171815784878776397988697718390784 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (916000222483864098111548631979098072951356578988882775649326001700270941744561196605595072434837909862990603725461694569370585907892439388198994348859195392 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (18590607352932250927890891834270109881106420603449397856124514518099775208389859943248381584141568361528184346438808769349819389305352010959 : Int) * (916000222483864098111548631979098072951356578988882775649326001700270941744561196605595072434837909862990603725461694569370585907892439388198994348859195392 : Int) = (18590607352932250927890891834270109881106420603449397856124514518099775208389859943248381584141568361528184346438808769349819389305352010959 : Int) * 1 * 1832000444967728196223097263958196145902713157977765551298652003400541883489122393211190144869675819725981207450923389138741171815784878776397988697718390784 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G010082P00LogY) * q11EdgeS005G010082P00LogP6) / ((1 : Rat) - (q11EdgeS005G010082P00LogY ^ 2)))) = N3.frac (18590607352932250927890891834270109881106420603449397856124514518099775208389859943248381584141568361528184346438808769349819389305352010959) (916000222483864098111548631979098072951356578988882775649326001700270941744561196605595072434837909862990603725461694569370585907892439388198994348859195392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G010082P00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G010082P00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G010082P00LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G010082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((996222983139 : Int) * 549755813888 - (498111491569 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G010082P00LogUp - q11EdgeS005G010082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (996222983138 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (498111491569 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (996222983138 : Int) = (1 : Int) * 1099511627776 * (498111491569 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082P00LogUp - q11EdgeS005G010082P00LogDown) / q11EdgeS005G010082P00LogDown) = N3.frac (1) (996222983138) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10220905466615511235606724295835807334073840114524935325034012788364607645063430694645641475203484388008277186154609210598453187338735 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (916000222483864098111548631979098072951356578988882775649326001700270941744561196605595072434837909862990603725461694569370585907892439388198994348859195392 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1008295127582428197233352301507967621198543927866990592979426464097396133613132621776317809087487386822092592662560438177340427906968 : Int) * 916000222483864098111548631979098072951356578988882775649326001700270941744561196605595072434837909862990603725461694569370585907892439388198994348859195392 - (18590607352932250927890891834270109881106420603449397856124514518099775208389859943248381584141568361528184346438808769349819389305352010959 : Int) * 10220905466615511235606724295835807334073840114524935325034012788364607645063430694645641475203484388008277186154609210598453187338735) * (50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560 : Int) = (-4970002024932185045514595740365031696463966163651091588382460062027499084230051192794272922105239888913226355970278992627084789951476612716076812458069758073 : Int) * 10220905466615511235606724295835807334073840114524935325034012788364607645063430694645641475203484388008277186154609210598453187338735 * 916000222483864098111548631979098072951356578988882775649326001700270941744561196605595072434837909862990603725461694569370585907892439388198994348859195392 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P00LogY) * q11EdgeS005G010082P00LogP6) / ((1 : Rat) - (q11EdgeS005G010082P00LogY ^ 2))))) = N3.frac (-4970002024932185045514595740365031696463966163651091588382460062027499084230051192794272922105239888913226355970278992627084789951476612716076812458069758073) (50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G010082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (4804612373028996028531568027386702920181714233816962495871823319770326785655104237871907137290581230398605652322806663638628218167694489131063908499456000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-4970002024932185045514595740365031696463966163651091588382460062027499084230051192794272922105239888913226355970278992627084789951476612716076812458069758073 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560) * (4804612373028996028531568027386702920181714233816962495871823319770326785655104237871907137290581230398605652322806663638628218167694489131063908499456000000000000000000000 : Int) = (2856327191681988833022797612325284946572263337643137111980702914867896236861812524365659947477541301445739906609521042648009793439790190164095787062163665618044806867661527 : Int) * 50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P00LogY) * q11EdgeS005G010082P00LogP6) / ((1 : Rat) - (q11EdgeS005G010082P00LogY ^ 2))))) + ((q11EdgeS005G010082P00LogK : Rat) * L2.lo)) = N3.frac (2856327191681988833022797612325284946572263337643137111980702914867896236861812524365659947477541301445739906609521042648009793439790190164095787062163665618044806867661527) (4804612373028996028531568027386702920181714233816962495871823319770326785655104237871907137290581230398605652322806663638628218167694489131063908499456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10220905466615511235606724295835807334073840114524935325034012788364607645063430694645641475203484388008277186154609210598453187338735 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (916000222483864098111548631979098072951356578988882775649326001700270941744561196605595072434837909862990603725461694569370585907892439388198994348859195392 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1008295127582428197233352301507967621198543927866990592979426464097396133613132621776317809087487386822092592662560438177340427906968 : Int) * 916000222483864098111548631979098072951356578988882775649326001700270941744561196605595072434837909862990603725461694569370585907892439388198994348859195392 + (18590607352932250927890891834270109881106420603449397856124514518099775208389859943248381584141568361528184346438808769349819389305352010959 : Int) * 10220905466615511235606724295835807334073840114524935325034012788364607645063430694645641475203484388008277186154609210598453187338735) * (50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560 : Int) = (-4970002024932183000547786917817429628465864393939004666676193682593734910533454201818999999220646131591252100397759224526806681682511984235943988869348552583 : Int) * 10220905466615511235606724295835807334073840114524935325034012788364607645063430694645641475203484388008277186154609210598453187338735 * 916000222483864098111548631979098072951356578988882775649326001700270941744561196605595072434837909862990603725461694569370585907892439388198994348859195392 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P00LogY) * q11EdgeS005G010082P00LogP6) / ((1 : Rat) - (q11EdgeS005G010082P00LogY ^ 2))))) = N3.frac (-4970002024932183000547786917817429628465864393939004666676193682593734910533454201818999999220646131591252100397759224526806681682511984235943988869348552583) (50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (996222983138 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-4970002024932183000547786917817429628465864393939004666676193682593734910533454201818999999220646131591252100397759224526806681682511984235943988869348552583 : Int) * 996222983138 + (1 : Int) * 50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560) * (50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560 : Int) = (-4970002024881611980716543248688563979299178852387588755294541532042973190837704335267349298918362569094681035626472296421010514638335779787910522899288387463 : Int) * 50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560 * 996222983138 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P00LogY) * q11EdgeS005G010082P00LogP6) / ((1 : Rat) - (q11EdgeS005G010082P00LogY ^ 2))))) + ((q11EdgeS005G010082P00LogUp - q11EdgeS005G010082P00LogDown) / q11EdgeS005G010082P00LogDown)) = N3.frac (-4970002024881611980716543248688563979299178852387588755294541532042973190837704335267349298918362569094681035626472296421010514638335779787910522899288387463) (50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G010082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (4804612373028996028531568027386702920181714233816962495871823319770326785655104237871907137290581230398605652322806663638628218167694489131063908499456000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-4970002024881611980716543248688563979299178852387588755294541532042973190837704335267349298918362569094681035626472296421010514638335779787910522899288387463 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560) * (4804612373028996028531568027386702920181714233816962495871823319770326785655104237871907137290581230398605652322806663638628218167694489131063908499456000000000000000000000 : Int) = (2856327191686811856327587394268899929421472406515813315431882718890581711834829243003168199142926374690965150113828101101430314080930291227774687950960992161504789233192233 : Int) * 50380012236612525396135174758850394012324611844388552660712930093514901795950865813307728983916085042464483204900393201315382224934084166350944689187255746560 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P00LogY) * q11EdgeS005G010082P00LogP6) / ((1 : Rat) - (q11EdgeS005G010082P00LogY ^ 2))))) + ((q11EdgeS005G010082P00LogUp - q11EdgeS005G010082P00LogDown) / q11EdgeS005G010082P00LogDown)) + ((q11EdgeS005G010082P00LogK : Rat) * L2.hi)) = N3.frac (2856327191686811856327587394268899929421472406515813315431882718890581711834829243003168199142926374690965150113828101101430314080930291227774687950960992161504789233192233) (4804612373028996028531568027386702920181714233816962495871823319770326785655104237871907137290581230398605652322806663638628218167694489131063908499456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4804612373028996028531568027386702920181714233816962495871823319770326785655104237871907137290581230398605652322806663638628218167694489131063908499456000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (653656261141 : Int) * 4804612373028996028531568027386702920181714233816962495871823319770326785655104237871907137290581230398605652322806663638628218167694489131063908499456000000000000000000000 ≤ (2856327191681988833022797612325284946572263337643137111980702914867896236861812524365659947477541301445739906609521042648009793439790190164095787062163665618044806867661527 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2856327191681988833022797612325284946572263337643137111980702914867896236861812524365659947477541301445739906609521042648009793439790190164095787062163665618044806867661527 : Int) * 1099511627776 < ((653656261141 : Int)+1) * 4804612373028996028531568027386702920181714233816962495871823319770326785655104237871907137290581230398605652322806663638628218167694489131063908499456000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P00LogY) * q11EdgeS005G010082P00LogP6) / ((1 : Rat) - (q11EdgeS005G010082P00LogY ^ 2))))) + ((q11EdgeS005G010082P00LogK : Rat) * L2.lo))) = N3.frac (653656261141) 1099511627776 := root129_rdn_cert (653656261141 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4804612373028996028531568027386702920181714233816962495871823319770326785655104237871907137290581230398605652322806663638628218167694489131063908499456000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((653656261143 : Int)-1) * 4804612373028996028531568027386702920181714233816962495871823319770326785655104237871907137290581230398605652322806663638628218167694489131063908499456000000000000000000000 < (2856327191686811856327587394268899929421472406515813315431882718890581711834829243003168199142926374690965150113828101101430314080930291227774687950960992161504789233192233 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2856327191686811856327587394268899929421472406515813315431882718890581711834829243003168199142926374690965150113828101101430314080930291227774687950960992161504789233192233 : Int) * 1099511627776 ≤ (653656261143 : Int) * 4804612373028996028531568027386702920181714233816962495871823319770326785655104237871907137290581230398605652322806663638628218167694489131063908499456000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P00LogY) * q11EdgeS005G010082P00LogP6) / ((1 : Rat) - (q11EdgeS005G010082P00LogY ^ 2))))) + ((q11EdgeS005G010082P00LogUp - q11EdgeS005G010082P00LogDown) / q11EdgeS005G010082P00LogDown)) + ((q11EdgeS005G010082P00LogK : Rat) * L2.hi))) = N3.frac (653656261143) 1099511627776 := root129_rup_cert (653656261143 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G010082P00LogPositive.lo = N3.frac (653656261141) (1099511627776) := by simp only [q11EdgeS005G010082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G010082P00LogPositive.hi = N3.frac (653656261143) (1099511627776) := by simp only [q11EdgeS005G010082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (653656261141 : Int) * 1099511627776 = (653656261141 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G010082P00LogY) * q11EdgeS005G010082P00LogP6) / ((1 : Rat) - (q11EdgeS005G010082P00LogY ^ 2))))) + ((q11EdgeS005G010082P00LogK : Rat) * L2.lo))) = q11EdgeS005G010082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (653656261143 : Int) * 1099511627776 = (653656261143 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G010082P00LogY * q11EdgeS005G010082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G010082P00LogY) * q11EdgeS005G010082P00LogP6) / ((1 : Rat) - (q11EdgeS005G010082P00LogY ^ 2))))) + ((q11EdgeS005G010082P00LogUp - q11EdgeS005G010082P00LogDown) / q11EdgeS005G010082P00LogDown)) + ((q11EdgeS005G010082P00LogK : Rat) * L2.hi))) = q11EdgeS005G010082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G010082P00LogValue : QI := ⟨((653656261141 : Rat) / 1099511627776), ((653656261143 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G010082P00LogValue_exact : logI q11EdgeS005G010082P00LogArgument = q11EdgeS005G010082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G010082P00LogArgument q11EdgeS005G010082P00LogK q11EdgeS005G010082P00LogPositive q11EdgeS005G010082P00LogValue q11EdgeS005G010082P00LogK_exact q11EdgeS005G010082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P00LogArgument = N3.frac (235290320877135771513537499972519443469560961) (129842639693216074863882738618942924025000000) := by simp only [q11EdgeS005G010082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (129842639693216074863882738618942924025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 129842639693216074863882738618942924025000000 < (235290320877135771513537499972519443469560961 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G010082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P00LogPositive.lo = N3.frac (653656261141) (1099511627776) := by simp only [q11EdgeS005G010082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G010082P00LogPositive.hi = N3.frac (653656261143) (1099511627776) := by simp only [q11EdgeS005G010082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G010082P00LogValue.lo = N3.frac (653656261141) (1099511627776) := by simp only [q11EdgeS005G010082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G010082P00LogValue.hi = N3.frac (653656261143) (1099511627776) := by simp only [q11EdgeS005G010082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (653656261141 : Int) * 1099511627776 = (653656261141 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G010082P00LogPositive.lo = q11EdgeS005G010082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (653656261143 : Int) * 1099511627776 = (653656261143 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G010082P00LogPositive.hi = q11EdgeS005G010082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G010082P00AtanMagnitude : Rat := ((35907338198705385939 : Rat) / 56545784350000000000)
def q11EdgeS005G010082P00AtanReduced : Rat := ((35907338198705385939 : Rat) / 56545784350000000000)
def q11EdgeS005G010082P00AtanRatio : Rat := ((-26008000255178456244 : Rat) / 333905151996116157817)
def q11EdgeS005G010082P00AtanDown : Rat := ((-42820691033 : Rat) / 549755813888)
def q11EdgeS005G010082P00AtanUp : Rat := ((-85641382065 : Rat) / 1099511627776)
def q11EdgeS005G010082P00AtanIndex : Nat := 3
theorem q11EdgeS005G010082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G010082P00AtanArgument = q11EdgeS005G010082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G010082P00AtanArgument = N3.frac (35907338198705385939) (56545784350000000000) := by simp only [q11EdgeS005G010082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (56545784350000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 56545784350000000000 ≤ (35907338198705385939 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G010082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082P00AtanMagnitude = N3.frac (35907338198705385939) (56545784350000000000) := by simp only [q11EdgeS005G010082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (56545784350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (56545784350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (35907338198705385939 : Int) * 56545784350000000000 = (35907338198705385939 : Int) * 56545784350000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P00AtanArgument = q11EdgeS005G010082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082P00AtanMagnitude = q11EdgeS005G010082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G010082P00AtanMagnitude = N3.frac (35907338198705385939) (56545784350000000000) := by simp only [q11EdgeS005G010082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (56545784350000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (35907338198705385939 : Int) * 1 ≤ (1 : Int) * 56545784350000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G010082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082P00AtanReduced = N3.frac (35907338198705385939) (56545784350000000000) := by simp only [q11EdgeS005G010082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (56545784350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (56545784350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (35907338198705385939 : Int) * 56545784350000000000 = (35907338198705385939 : Int) * 56545784350000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P00AtanMagnitude = q11EdgeS005G010082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G010082P00AtanIndex_exact : atIdx q11EdgeS005G010082P00AtanReduced = q11EdgeS005G010082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G010082P00AtanReduced = N3.frac (35907338198705385939) (56545784350000000000) := by simp only [q11EdgeS005G010082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (56545784350000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 56545784350000000000 ≤ (35907338198705385939 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (56545784350000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 56545784350000000000 ≤ (35907338198705385939 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (56545784350000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 56545784350000000000 ≤ (35907338198705385939 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G010082P00AtanIndex]
theorem q11EdgeS005G010082P00AtanRatio_exact : (q11EdgeS005G010082P00AtanReduced - (q11EdgeS005G010082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082P00AtanReduced * ((q11EdgeS005G010082P00AtanIndex : Rat) / 4)) = q11EdgeS005G010082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G010082P00AtanReduced = N3.frac (35907338198705385939) (56545784350000000000) := by simp only [q11EdgeS005G010082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G010082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G010082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G010082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G010082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (56545784350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (56545784350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((35907338198705385939 : Int) * 4 - (3 : Int) * 56545784350000000000) * (56545784350000000000 : Int) = (-6502000063794614061 : Int) * 56545784350000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G010082P00AtanReduced - ((q11EdgeS005G010082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6502000063794614061) (56545784350000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (56545784350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (226183137400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (35907338198705385939 : Int) * (3 : Int) * (226183137400000000000 : Int) = (107722014596116157817 : Int) * 56545784350000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G010082P00AtanReduced * ((q11EdgeS005G010082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (107722014596116157817) (226183137400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (226183137400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (226183137400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 226183137400000000000 + (107722014596116157817 : Int) * 1) * (226183137400000000000 : Int) = (333905151996116157817 : Int) * 1 * 226183137400000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G010082P00AtanReduced * ((q11EdgeS005G010082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (333905151996116157817) (226183137400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (56545784350000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (226183137400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (333905151996116157817 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (333905151996116157817 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-6502000063794614061 : Int) * 226183137400000000000 * (333905151996116157817 : Int) = (-26008000255178456244 : Int) * 56545784350000000000 * (333905151996116157817 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G010082P00AtanReduced - ((q11EdgeS005G010082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P00AtanReduced * ((q11EdgeS005G010082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-26008000255178456244) (333905151996116157817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G010082P00AtanRatio = N3.frac (-26008000255178456244) (333905151996116157817) := by simp only [q11EdgeS005G010082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (333905151996116157817 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (333905151996116157817 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-26008000255178456244 : Int) * 333905151996116157817 = (-26008000255178456244 : Int) * 333905151996116157817 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082P00AtanReduced - ((q11EdgeS005G010082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082P00AtanReduced * ((q11EdgeS005G010082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082P00AtanDown_exact : rdn q11EdgeS005G010082P00AtanRatio = q11EdgeS005G010082P00AtanDown := by
  have hBridge1 : q11EdgeS005G010082P00AtanRatio = N3.frac (-26008000255178456244) (333905151996116157817) := by simp only [q11EdgeS005G010082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (333905151996116157817 : Nat) := by decide +kernel
  have hInt3 : (-85641382066 : Int) * 333905151996116157817 ≤ (-26008000255178456244 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-26008000255178456244 : Int) * 1099511627776 < ((-85641382066 : Int)+1) * 333905151996116157817 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G010082P00AtanRatio) = N3.frac (-85641382066) 1099511627776 := root129_rdn_cert (-85641382066 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P00AtanDown = N3.frac (-42820691033) (549755813888) := by simp only [q11EdgeS005G010082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-85641382066 : Int) * 549755813888 = (-42820691033 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G010082P00AtanRatio) = q11EdgeS005G010082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G010082P00AtanUp_exact : rup q11EdgeS005G010082P00AtanRatio = q11EdgeS005G010082P00AtanUp := by
  have hBridge1 : q11EdgeS005G010082P00AtanRatio = N3.frac (-26008000255178456244) (333905151996116157817) := by simp only [q11EdgeS005G010082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (333905151996116157817 : Nat) := by decide +kernel
  have hInt3 : ((-85641382065 : Int)-1) * 333905151996116157817 < (-26008000255178456244 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-26008000255178456244 : Int) * 1099511627776 ≤ (-85641382065 : Int) * 333905151996116157817 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G010082P00AtanRatio) = N3.frac (-85641382065) 1099511627776 := root129_rup_cert (-85641382065 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G010082P00AtanUp = N3.frac (-85641382065) (1099511627776) := by simp only [q11EdgeS005G010082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-85641382065 : Int) * 1099511627776 = (-85641382065 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G010082P00AtanRatio) = q11EdgeS005G010082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G010082P00AtanH0 : Rat := ((8720182474914014890825045433852973146044174785257296268678856974045541419390858269073926366687711809106091678931645284917 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G010082P00AtanH1 : Rat := ((9602044067154451877821866136215865891193866676869152158686758071036890219187514241967350768830587 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G010082P00AtanH2 : Rat := ((19049123019001476248583182010155387717444388130931407456164503524696302037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G010082P00AtanH3 : Rat := ((9000581712894820574349600742453195372741217634655 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G010082P00AtanH4 : Rat := ((3308043499715337410978183 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G010082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082P00AtanP1 : Rat := ((1833611580543646607089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G010082P00AtanP2 : Rat := ((3362131428303769828667752614639381545053921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G010082P00AtanP3 : Rat := ((6164843122247543459084445096561278079064669558255066741205845969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G010082P00AtanP4 : Rat := ((11303927741187947359776328980425310936454975479750914058306213797554527209578797474241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G010082P00AtanP5 : Rat := ((20727012811870805198592354328800180302328570175068924234074343255796361422155126614202093378443802525494449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G010082P00AtanP6 : Rat := ((38005290721922840066326937305580334378106267175461384195486205771298835179128550236033356256994051036131993405964006620953548961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G010082P00AtanH6_exact : hsum (-q11EdgeS005G010082P00AtanDown ^ 2) 6 0 = q11EdgeS005G010082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G010082P00AtanDown = N3.frac (-42820691033) (549755813888) := by simp only [q11EdgeS005G010082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42820691033 : Int) * (-42820691033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1833611580543646607089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P00AtanDown ^ 2) = (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) := pow_two q11EdgeS005G010082P00AtanDown
  have hBridge8 : (q11EdgeS005G010082P00AtanDown ^ 2) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P00AtanDown ^ 2)) = N3.frac (-1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G010082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G010082P00AtanH5_exact : hsum (-q11EdgeS005G010082P00AtanDown ^ 2) 5 1 = q11EdgeS005G010082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G010082P00AtanDown = N3.frac (-42820691033) (549755813888) := by simp only [q11EdgeS005G010082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42820691033 : Int) * (-42820691033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1833611580543646607089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P00AtanDown ^ 2) = (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) := pow_two q11EdgeS005G010082P00AtanDown
  have hBridge8 : (q11EdgeS005G010082P00AtanDown ^ 2) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P00AtanDown ^ 2)) = N3.frac (-1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1833611580543646607089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH6)) = q11EdgeS005G010082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P00AtanDown ^ 2) 5 0 q11EdgeS005G010082P00AtanH6 q11EdgeS005G010082P00AtanH5 q11EdgeS005G010082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d09f2d173f6ef458 : q11EdgeS005G010082P00AtanH4 = N3.frac (3308043499715337410978183) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P00AtanH4_exact : hsum (-q11EdgeS005G010082P00AtanDown ^ 2) 4 2 = q11EdgeS005G010082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G010082P00AtanDown = N3.frac (-42820691033) (549755813888) := by simp only [q11EdgeS005G010082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42820691033 : Int) * (-42820691033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1833611580543646607089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P00AtanDown ^ 2) = (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) := pow_two q11EdgeS005G010082P00AtanDown
  have hBridge8 : (q11EdgeS005G010082P00AtanDown ^ 2) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P00AtanDown ^ 2)) = N3.frac (-1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P00AtanH4 = N3.frac (3308043499715337410978183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d09f2d173f6ef458
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1833611580543646607089 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1833611580543646607089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH5) = N3.frac (-1833611580543646607089) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1833611580543646607089 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308043499715337410978183 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH5)) = N3.frac (3308043499715337410978183) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308043499715337410978183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308043499715337410978183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH5)) = q11EdgeS005G010082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P00AtanDown ^ 2) 4 1 q11EdgeS005G010082P00AtanH5 q11EdgeS005G010082P00AtanH4 q11EdgeS005G010082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_21889a76430000d1 : q11EdgeS005G010082P00AtanH3 = N3.frac (9000581712894820574349600742453195372741217634655) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P00AtanH3_exact : hsum (-q11EdgeS005G010082P00AtanDown ^ 2) 3 3 = q11EdgeS005G010082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G010082P00AtanDown = N3.frac (-42820691033) (549755813888) := by simp only [q11EdgeS005G010082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42820691033 : Int) * (-42820691033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1833611580543646607089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P00AtanDown ^ 2) = (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) := pow_two q11EdgeS005G010082P00AtanDown
  have hBridge8 : (q11EdgeS005G010082P00AtanDown ^ 2) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P00AtanDown ^ 2)) = N3.frac (-1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P00AtanH3 = N3.frac (9000581712894820574349600742453195372741217634655) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_21889a76430000d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P00AtanH4 = N3.frac (3308043499715337410978183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d09f2d173f6ef458
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1833611580543646607089 : Int) * (3308043499715337410978183 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6065666870020176005099879996972258768552139287 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH4) = N3.frac (-6065666870020176005099879996972258768552139287) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6065666870020176005099879996972258768552139287 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9000581712894820574349600742453195372741217634655 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH4)) = N3.frac (9000581712894820574349600742453195372741217634655) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9000581712894820574349600742453195372741217634655 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9000581712894820574349600742453195372741217634655 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH4)) = q11EdgeS005G010082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P00AtanDown ^ 2) 3 2 q11EdgeS005G010082P00AtanH4 q11EdgeS005G010082P00AtanH3 q11EdgeS005G010082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5261df7cf2bcb58c : q11EdgeS005G010082P00AtanH2 = N3.frac (19049123019001476248583182010155387717444388130931407456164503524696302037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P00AtanH2_exact : hsum (-q11EdgeS005G010082P00AtanDown ^ 2) 2 4 = q11EdgeS005G010082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G010082P00AtanDown = N3.frac (-42820691033) (549755813888) := by simp only [q11EdgeS005G010082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42820691033 : Int) * (-42820691033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1833611580543646607089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P00AtanDown ^ 2) = (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) := pow_two q11EdgeS005G010082P00AtanDown
  have hBridge8 : (q11EdgeS005G010082P00AtanDown ^ 2) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P00AtanDown ^ 2)) = N3.frac (-1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P00AtanH2 = N3.frac (19049123019001476248583182010155387717444388130931407456164503524696302037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5261df7cf2bcb58c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P00AtanH3 = N3.frac (9000581712894820574349600742453195372741217634655) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_21889a76430000d1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1833611580543646607089 : Int) * (9000581712894820574349600742453195372741217634655 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-16503570860393314037192248015305367350017187984980814949202724735069295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH3) = N3.frac (-16503570860393314037192248015305367350017187984980814949202724735069295) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-16503570860393314037192248015305367350017187984980814949202724735069295 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19049123019001476248583182010155387717444388130931407456164503524696302037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH3)) = N3.frac (19049123019001476248583182010155387717444388130931407456164503524696302037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19049123019001476248583182010155387717444388130931407456164503524696302037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19049123019001476248583182010155387717444388130931407456164503524696302037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH3)) = q11EdgeS005G010082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P00AtanDown ^ 2) 2 3 q11EdgeS005G010082P00AtanH3 q11EdgeS005G010082P00AtanH2 q11EdgeS005G010082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ab4f30f53b948625 : q11EdgeS005G010082P00AtanH1 = N3.frac (9602044067154451877821866136215865891193866676869152158686758071036890219187514241967350768830587) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P00AtanH1_exact : hsum (-q11EdgeS005G010082P00AtanDown ^ 2) 1 5 = q11EdgeS005G010082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G010082P00AtanDown = N3.frac (-42820691033) (549755813888) := by simp only [q11EdgeS005G010082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42820691033 : Int) * (-42820691033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1833611580543646607089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P00AtanDown ^ 2) = (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) := pow_two q11EdgeS005G010082P00AtanDown
  have hBridge8 : (q11EdgeS005G010082P00AtanDown ^ 2) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P00AtanDown ^ 2)) = N3.frac (-1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P00AtanH1 = N3.frac (9602044067154451877821866136215865891193866676869152158686758071036890219187514241967350768830587) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ab4f30f53b948625
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P00AtanH2 = N3.frac (19049123019001476248583182010155387717444388130931407456164503524696302037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5261df7cf2bcb58c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1833611580543646607089 : Int) * (19049123019001476248583182010155387717444388130931407456164503524696302037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-34928692566841657983798202166293063361304117357152330722746058004765184236860114581560209340293 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH2) = N3.frac (-34928692566841657983798202166293063361304117357152330722746058004765184236860114581560209340293) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-34928692566841657983798202166293063361304117357152330722746058004765184236860114581560209340293 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9602044067154451877821866136215865891193866676869152158686758071036890219187514241967350768830587 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH2)) = N3.frac (9602044067154451877821866136215865891193866676869152158686758071036890219187514241967350768830587) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9602044067154451877821866136215865891193866676869152158686758071036890219187514241967350768830587 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9602044067154451877821866136215865891193866676869152158686758071036890219187514241967350768830587 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH2)) = q11EdgeS005G010082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P00AtanDown ^ 2) 1 4 q11EdgeS005G010082P00AtanH2 q11EdgeS005G010082P00AtanH1 q11EdgeS005G010082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_32a7a024b06d6fea : q11EdgeS005G010082P00AtanH0 = N3.frac (8720182474914014890825045433852973146044174785257296268678856974045541419390858269073926366687711809106091678931645284917) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P00AtanH0_exact : hsum (-q11EdgeS005G010082P00AtanDown ^ 2) 0 6 = q11EdgeS005G010082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G010082P00AtanDown = N3.frac (-42820691033) (549755813888) := by simp only [q11EdgeS005G010082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-42820691033 : Int) * (-42820691033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1833611580543646607089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082P00AtanDown ^ 2) = (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) := pow_two q11EdgeS005G010082P00AtanDown
  have hBridge8 : (q11EdgeS005G010082P00AtanDown ^ 2) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082P00AtanDown ^ 2)) = N3.frac (-1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082P00AtanH0 = N3.frac (8720182474914014890825045433852973146044174785257296268678856974045541419390858269073926366687711809106091678931645284917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_32a7a024b06d6fea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G010082P00AtanH1 = N3.frac (9602044067154451877821866136215865891193866676869152158686758071036890219187514241967350768830587) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ab4f30f53b948625
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1833611580543646607089 : Int) * (9602044067154451877821866136215865891193866676869152158686758071036890219187514241967350768830587 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-17606419198424819289954498754874651370308195361121184405356571279989840656363156113301317995567083399186144198794231243 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH1) = N3.frac (-17606419198424819289954498754874651370308195361121184405356571279989840656363156113301317995567083399186144198794231243) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-17606419198424819289954498754874651370308195361121184405356571279989840656363156113301317995567083399186144198794231243 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8720182474914014890825045433852973146044174785257296268678856974045541419390858269073926366687711809106091678931645284917 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH1)) = N3.frac (8720182474914014890825045433852973146044174785257296268678856974045541419390858269073926366687711809106091678931645284917) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8720182474914014890825045433852973146044174785257296268678856974045541419390858269073926366687711809106091678931645284917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8720182474914014890825045433852973146044174785257296268678856974045541419390858269073926366687711809106091678931645284917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G010082P00AtanDown ^ 2)) * q11EdgeS005G010082P00AtanH1)) = q11EdgeS005G010082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G010082P00AtanDown ^ 2) 0 5 q11EdgeS005G010082P00AtanH1 q11EdgeS005G010082P00AtanH0 q11EdgeS005G010082P00AtanH1_exact hBridge33
theorem q11EdgeS005G010082P00AtanP0_exact : (q11EdgeS005G010082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G010082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_45c91ffaf6a9845e : q11EdgeS005G010082P00AtanP1 = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P00AtanP1_exact : (q11EdgeS005G010082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G010082P00AtanP1 = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_45c91ffaf6a9845e
  have hBridge2 : q11EdgeS005G010082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G010082P00AtanDown = N3.frac (-42820691033) (549755813888) := by simp only [q11EdgeS005G010082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42820691033 : Int) * (-42820691033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1833611580543646607089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P00AtanDown ^ 2) = (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) := pow_two q11EdgeS005G010082P00AtanDown
  have hBridge10 : (q11EdgeS005G010082P00AtanDown ^ 2) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1833611580543646607089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1833611580543646607089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P00AtanP0 * (q11EdgeS005G010082P00AtanDown ^ 2)) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1833611580543646607089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1833611580543646607089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P00AtanP0 * (q11EdgeS005G010082P00AtanDown ^ 2)) = q11EdgeS005G010082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P00AtanDown ^ 2) 0 q11EdgeS005G010082P00AtanP0 q11EdgeS005G010082P00AtanP1 q11EdgeS005G010082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7a308855e8aef2e2 : q11EdgeS005G010082P00AtanP2 = N3.frac (3362131428303769828667752614639381545053921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P00AtanP2_exact : (q11EdgeS005G010082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G010082P00AtanP2 = N3.frac (3362131428303769828667752614639381545053921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7a308855e8aef2e2
  have hBridge2 : q11EdgeS005G010082P00AtanP1 = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_45c91ffaf6a9845e
  have hBridge3 : q11EdgeS005G010082P00AtanDown = N3.frac (-42820691033) (549755813888) := by simp only [q11EdgeS005G010082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42820691033 : Int) * (-42820691033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1833611580543646607089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P00AtanDown ^ 2) = (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) := pow_two q11EdgeS005G010082P00AtanDown
  have hBridge10 : (q11EdgeS005G010082P00AtanDown ^ 2) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1833611580543646607089 : Int) * (1833611580543646607089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3362131428303769828667752614639381545053921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P00AtanP1 * (q11EdgeS005G010082P00AtanDown ^ 2)) = N3.frac (3362131428303769828667752614639381545053921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3362131428303769828667752614639381545053921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3362131428303769828667752614639381545053921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P00AtanP1 * (q11EdgeS005G010082P00AtanDown ^ 2)) = q11EdgeS005G010082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P00AtanDown ^ 2) 1 q11EdgeS005G010082P00AtanP1 q11EdgeS005G010082P00AtanP2 q11EdgeS005G010082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b93332a2067e7ed2 : q11EdgeS005G010082P00AtanP3 = N3.frac (6164843122247543459084445096561278079064669558255066741205845969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P00AtanP3_exact : (q11EdgeS005G010082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G010082P00AtanP3 = N3.frac (6164843122247543459084445096561278079064669558255066741205845969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b93332a2067e7ed2
  have hBridge2 : q11EdgeS005G010082P00AtanP2 = N3.frac (3362131428303769828667752614639381545053921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7a308855e8aef2e2
  have hBridge3 : q11EdgeS005G010082P00AtanDown = N3.frac (-42820691033) (549755813888) := by simp only [q11EdgeS005G010082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42820691033 : Int) * (-42820691033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1833611580543646607089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P00AtanDown ^ 2) = (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) := pow_two q11EdgeS005G010082P00AtanDown
  have hBridge10 : (q11EdgeS005G010082P00AtanDown ^ 2) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3362131428303769828667752614639381545053921 : Int) * (1833611580543646607089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6164843122247543459084445096561278079064669558255066741205845969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P00AtanP2 * (q11EdgeS005G010082P00AtanDown ^ 2)) = N3.frac (6164843122247543459084445096561278079064669558255066741205845969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6164843122247543459084445096561278079064669558255066741205845969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6164843122247543459084445096561278079064669558255066741205845969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P00AtanP2 * (q11EdgeS005G010082P00AtanDown ^ 2)) = q11EdgeS005G010082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P00AtanDown ^ 2) 2 q11EdgeS005G010082P00AtanP2 q11EdgeS005G010082P00AtanP3 q11EdgeS005G010082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b62d23c23b48dc1b : q11EdgeS005G010082P00AtanP4 = N3.frac (11303927741187947359776328980425310936454975479750914058306213797554527209578797474241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P00AtanP4_exact : (q11EdgeS005G010082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G010082P00AtanP4 = N3.frac (11303927741187947359776328980425310936454975479750914058306213797554527209578797474241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b62d23c23b48dc1b
  have hBridge2 : q11EdgeS005G010082P00AtanP3 = N3.frac (6164843122247543459084445096561278079064669558255066741205845969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b93332a2067e7ed2
  have hBridge3 : q11EdgeS005G010082P00AtanDown = N3.frac (-42820691033) (549755813888) := by simp only [q11EdgeS005G010082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42820691033 : Int) * (-42820691033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1833611580543646607089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P00AtanDown ^ 2) = (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) := pow_two q11EdgeS005G010082P00AtanDown
  have hBridge10 : (q11EdgeS005G010082P00AtanDown ^ 2) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6164843122247543459084445096561278079064669558255066741205845969 : Int) * (1833611580543646607089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (11303927741187947359776328980425310936454975479750914058306213797554527209578797474241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P00AtanP3 * (q11EdgeS005G010082P00AtanDown ^ 2)) = N3.frac (11303927741187947359776328980425310936454975479750914058306213797554527209578797474241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11303927741187947359776328980425310936454975479750914058306213797554527209578797474241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (11303927741187947359776328980425310936454975479750914058306213797554527209578797474241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P00AtanP3 * (q11EdgeS005G010082P00AtanDown ^ 2)) = q11EdgeS005G010082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P00AtanDown ^ 2) 3 q11EdgeS005G010082P00AtanP3 q11EdgeS005G010082P00AtanP4 q11EdgeS005G010082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8c7808e6c07407eb : q11EdgeS005G010082P00AtanP5 = N3.frac (20727012811870805198592354328800180302328570175068924234074343255796361422155126614202093378443802525494449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P00AtanP5_exact : (q11EdgeS005G010082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G010082P00AtanP5 = N3.frac (20727012811870805198592354328800180302328570175068924234074343255796361422155126614202093378443802525494449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8c7808e6c07407eb
  have hBridge2 : q11EdgeS005G010082P00AtanP4 = N3.frac (11303927741187947359776328980425310936454975479750914058306213797554527209578797474241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b62d23c23b48dc1b
  have hBridge3 : q11EdgeS005G010082P00AtanDown = N3.frac (-42820691033) (549755813888) := by simp only [q11EdgeS005G010082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42820691033 : Int) * (-42820691033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1833611580543646607089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P00AtanDown ^ 2) = (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) := pow_two q11EdgeS005G010082P00AtanDown
  have hBridge10 : (q11EdgeS005G010082P00AtanDown ^ 2) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11303927741187947359776328980425310936454975479750914058306213797554527209578797474241 : Int) * (1833611580543646607089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (20727012811870805198592354328800180302328570175068924234074343255796361422155126614202093378443802525494449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P00AtanP4 * (q11EdgeS005G010082P00AtanDown ^ 2)) = N3.frac (20727012811870805198592354328800180302328570175068924234074343255796361422155126614202093378443802525494449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20727012811870805198592354328800180302328570175068924234074343255796361422155126614202093378443802525494449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (20727012811870805198592354328800180302328570175068924234074343255796361422155126614202093378443802525494449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P00AtanP4 * (q11EdgeS005G010082P00AtanDown ^ 2)) = q11EdgeS005G010082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P00AtanDown ^ 2) 4 q11EdgeS005G010082P00AtanP4 q11EdgeS005G010082P00AtanP5 q11EdgeS005G010082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_779fdb165c906c0b : q11EdgeS005G010082P00AtanP6 = N3.frac (38005290721922840066326937305580334378106267175461384195486205771298835179128550236033356256994051036131993405964006620953548961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P00AtanP6_exact : (q11EdgeS005G010082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G010082P00AtanP6 = N3.frac (38005290721922840066326937305580334378106267175461384195486205771298835179128550236033356256994051036131993405964006620953548961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_779fdb165c906c0b
  have hBridge2 : q11EdgeS005G010082P00AtanP5 = N3.frac (20727012811870805198592354328800180302328570175068924234074343255796361422155126614202093378443802525494449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8c7808e6c07407eb
  have hBridge3 : q11EdgeS005G010082P00AtanDown = N3.frac (-42820691033) (549755813888) := by simp only [q11EdgeS005G010082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-42820691033 : Int) * (-42820691033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1833611580543646607089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G010082P00AtanDown ^ 2) = (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanDown) := pow_two q11EdgeS005G010082P00AtanDown
  have hBridge10 : (q11EdgeS005G010082P00AtanDown ^ 2) = N3.frac (1833611580543646607089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20727012811870805198592354328800180302328570175068924234074343255796361422155126614202093378443802525494449 : Int) * (1833611580543646607089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (38005290721922840066326937305580334378106267175461384195486205771298835179128550236033356256994051036131993405964006620953548961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G010082P00AtanP5 * (q11EdgeS005G010082P00AtanDown ^ 2)) = N3.frac (38005290721922840066326937305580334378106267175461384195486205771298835179128550236033356256994051036131993405964006620953548961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38005290721922840066326937305580334378106267175461384195486205771298835179128550236033356256994051036131993405964006620953548961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (38005290721922840066326937305580334378106267175461384195486205771298835179128550236033356256994051036131993405964006620953548961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082P00AtanP5 * (q11EdgeS005G010082P00AtanDown ^ 2)) = q11EdgeS005G010082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082P00AtanDown ^ 2) 5 q11EdgeS005G010082P00AtanP5 q11EdgeS005G010082P00AtanP6 q11EdgeS005G010082P00AtanP5_exact hBridge19
def q11EdgeS005G010082P00AtanSeries : QI := ⟨((-1467108585464639136780368358653974087407904456004406890325747400781564083321947871685386466559590235214014009793543218653620709081270230461098083354879702337 : Rat) / (45045 * 2 ^ 507)), ((-1467108585447462433583877773827757826017792506170278181345731007436546025576329869826259100511624489333002050822498209379772510398241577277174549613198199487 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G010082P00AtanShifted : QI := ⟨((1018339543507993658090483740991672336443117395624262072934847404936705208145491017287537254361714300899438172562397389157827873512689323004779001339784008073042981677430927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1018339543509631756160186287059634937183412729339749496552010206620933277354230220158634945940190630916773656336446577240235109143764607384637556011146265745720132355229553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G010082P00AtanPositive : QI := ⟨((1018339543507993658090483740991672336443117395624262072934847404936705208145491017287537254361714300899438172562397389157827873512689323004779001339784008073042981677430927 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1018339543509631756160186287059634937183412729339749496552010206620933277354230220158634945940190630916773656336446577240235109143764607384637556011146265745720132355229553 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G010082P00AtanValue : QI := ⟨((311034067357 : Rat) / 549755813888), ((155517033679 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_66117bcfaf980828 : q11EdgeS005G010082P00AtanSeries.lo = N3.frac (-1467108585464639136780368358653974087407904456004406890325747400781564083321947871685386466559590235214014009793543218653620709081270230461098083354879702337) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_291a08d6923d94af : q11EdgeS005G010082P00AtanSeries.hi = N3.frac (-1467108585447462433583877773827757826017792506170278181345731007436546025576329869826259100511624489333002050822498209379772510398241577277174549613198199487) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P00AtanSeries_exact : atser q11EdgeS005G010082P00AtanRatio = q11EdgeS005G010082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G010082P00AtanRatio q11EdgeS005G010082P00AtanDown q11EdgeS005G010082P00AtanUp q11EdgeS005G010082P00AtanH0 q11EdgeS005G010082P00AtanP6 q11EdgeS005G010082P00AtanSeries
    q11EdgeS005G010082P00AtanDown_exact q11EdgeS005G010082P00AtanUp_exact q11EdgeS005G010082P00AtanH0_exact q11EdgeS005G010082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P00AtanDown = N3.frac (-42820691033) (549755813888) := by simp only [q11EdgeS005G010082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082P00AtanUp = N3.frac (-85641382065) (1099511627776) := by simp only [q11EdgeS005G010082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G010082P00AtanH0 = N3.frac (8720182474914014890825045433852973146044174785257296268678856974045541419390858269073926366687711809106091678931645284917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_32a7a024b06d6fea
  have hBridge7 : q11EdgeS005G010082P00AtanP6 = N3.frac (38005290721922840066326937305580334378106267175461384195486205771298835179128550236033356256994051036131993405964006620953548961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_779fdb165c906c0b
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-42820691033 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G010082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-42820691033 : Int) * (8720182474914014890825045433852973146044174785257296268678856974045541419390858269073926366687711809106091678931645284917 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-373404239509674304881580496981205601835203594648951806930041089585201429190940217004707779984126770975477427701704218271782112049261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanH0) = N3.frac (-373404239509674304881580496981205601835203594648951806930041089585201429190940217004707779984126770975477427701704218271782112049261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G010082P00AtanDown) = N3.frac (42820691033) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-42820691033) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (42820691033 : Int) * (38005290721922840066326937305580334378106267175461384195486205771298835179128550236033356256994051036131993405964006620953548961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1627412811622799454146059009527417005165716666361381531857424090546248880318254859846403571762759604737241609043178067034618263903819166713 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G010082P00AtanDown) * q11EdgeS005G010082P00AtanP6) = N3.frac (1627412811622799454146059009527417005165716666361381531857424090546248880318254859846403571762759604737241609043178067034618263903819166713) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1627412811622799454146059009527417005165716666361381531857424090546248880318254859846403571762759604737241609043178067034618263903819166713 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1627412811622799454146059009527417005165716666361381531857424090546248880318254859846403571762759604737241609043178067034618263903819166713 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G010082P00AtanDown) * q11EdgeS005G010082P00AtanP6) / (13 : Rat)) = N3.frac (1627412811622799454146059009527417005165716666361381531857424090546248880318254859846403571762759604737241609043178067034618263903819166713) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-373404239509674304881580496981205601835203594648951806930041089585201429190940217004707779984126770975477427701704218271782112049261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1627412811622799454146059009527417005165716666361381531857424090546248880318254859846403571762759604737241609043178067034618263903819166713 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1467108585464639136780368358653974087407904456004406890325747400781564083321947871685386466559590235214014009793543218653620709081270230461098083354879702337 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanH0) - (((-q11EdgeS005G010082P00AtanDown) * q11EdgeS005G010082P00AtanP6) / (13 : Rat))) = N3.frac (-1467108585464639136780368358653974087407904456004406890325747400781564083321947871685386466559590235214014009793543218653620709081270230461098083354879702337) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-373404239509674304881580496981205601835203594648951806930041089585201429190940217004707779984126770975477427701704218271782112049261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1627412811622799454146059009527417005165716666361381531857424090546248880318254859846403571762759604737241609043178067034618263903819166713 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1467108585464627858809583812653756855218968431004561091909249516407548311373000386180645861053411499637261693869482389569270039857265680556529229888054381247 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanH0) + (((-q11EdgeS005G010082P00AtanDown) * q11EdgeS005G010082P00AtanP6) / (13 : Rat))) = N3.frac (-1467108585464627858809583812653756855218968431004561091909249516407548311373000386180645861053411499637261693869482389569270039857265680556529229888054381247) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-85641382065 : Int) * 549755813888 - (-42820691033 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G010082P00AtanUp - q11EdgeS005G010082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1467108585464627858809583812653756855218968431004561091909249516407548311373000386180645861053411499637261693869482389569270039857265680556529229888054381247 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1467108585447462433583877773827757826017792506170278181345731007436546025576329869826259100511624489333002050822498209379772510398241577277174549613198199487 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanH0) + (((-q11EdgeS005G010082P00AtanDown) * q11EdgeS005G010082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P00AtanUp - q11EdgeS005G010082P00AtanDown)) = N3.frac (-1467108585447462433583877773827757826017792506170278181345731007436546025576329869826259100511624489333002050822498209379772510398241577277174549613198199487) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G010082P00AtanSeries.lo = N3.frac (-1467108585464639136780368358653974087407904456004406890325747400781564083321947871685386466559590235214014009793543218653620709081270230461098083354879702337) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66117bcfaf980828
  have hBridge53 : q11EdgeS005G010082P00AtanSeries.hi = N3.frac (-1467108585447462433583877773827757826017792506170278181345731007436546025576329869826259100511624489333002050822498209379772510398241577277174549613198199487) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_291a08d6923d94af
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1467108585464639136780368358653974087407904456004406890325747400781564083321947871685386466559590235214014009793543218653620709081270230461098083354879702337 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1467108585464639136780368358653974087407904456004406890325747400781564083321947871685386466559590235214014009793543218653620709081270230461098083354879702337 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanH0) - (((-q11EdgeS005G010082P00AtanDown) * q11EdgeS005G010082P00AtanP6) / (13 : Rat))) = q11EdgeS005G010082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1467108585447462433583877773827757826017792506170278181345731007436546025576329869826259100511624489333002050822498209379772510398241577277174549613198199487 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1467108585447462433583877773827757826017792506170278181345731007436546025576329869826259100511624489333002050822498209379772510398241577277174549613198199487 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G010082P00AtanDown * q11EdgeS005G010082P00AtanH0) + (((-q11EdgeS005G010082P00AtanDown) * q11EdgeS005G010082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G010082P00AtanUp - q11EdgeS005G010082P00AtanDown)) = q11EdgeS005G010082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_aeb9952ce70d6108 : q11EdgeS005G010082P00AtanShifted.lo = N3.frac (1018339543507993658090483740991672336443117395624262072934847404936705208145491017287537254361714300899438172562397389157827873512689323004779001339784008073042981677430927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed92a3ca4320134f : q11EdgeS005G010082P00AtanShifted.hi = N3.frac (1018339543509631756160186287059634937183412729339749496552010206620933277354230220158634945940190630916773656336446577240235109143764607384637556011146265745720132355229553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P00AtanShifted_exact : atanS q11EdgeS005G010082P00AtanReduced = q11EdgeS005G010082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G010082P00AtanReduced q11EdgeS005G010082P00AtanRatio q11EdgeS005G010082P00AtanIndex q11EdgeS005G010082P00AtanSeries q11EdgeS005G010082P00AtanShifted
    q11EdgeS005G010082P00AtanIndex_exact q11EdgeS005G010082P00AtanRatio_exact q11EdgeS005G010082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082P00AtanSeries.lo = N3.frac (-1467108585464639136780368358653974087407904456004406890325747400781564083321947871685386466559590235214014009793543218653620709081270230461098083354879702337) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66117bcfaf980828
  have hBridge9 : q11EdgeS005G010082P00AtanSeries.hi = N3.frac (-1467108585447462433583877773827757826017792506170278181345731007436546025576329869826259100511624489333002050822498209379772510398241577277174549613198199487) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_291a08d6923d94af
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1467108585464639136780368358653974087407904456004406890325747400781564083321947871685386466559590235214014009793543218653620709081270230461098083354879702337 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1018339543507993658090483740991672336443117395624262072934847404936705208145491017287537254361714300899438172562397389157827873512689323004779001339784008073042981677430927 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G010082P00AtanSeries.lo) = N3.frac (1018339543507993658090483740991672336443117395624262072934847404936705208145491017287537254361714300899438172562397389157827873512689323004779001339784008073042981677430927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1467108585447462433583877773827757826017792506170278181345731007436546025576329869826259100511624489333002050822498209379772510398241577277174549613198199487 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1018339543509631756160186287059634937183412729339749496552010206620933277354230220158634945940190630916773656336446577240235109143764607384637556011146265745720132355229553 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G010082P00AtanSeries.hi) = N3.frac (1018339543509631756160186287059634937183412729339749496552010206620933277354230220158634945940190630916773656336446577240235109143764607384637556011146265745720132355229553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G010082P00AtanShifted.lo = N3.frac (1018339543507993658090483740991672336443117395624262072934847404936705208145491017287537254361714300899438172562397389157827873512689323004779001339784008073042981677430927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aeb9952ce70d6108
  have hBridge21 : q11EdgeS005G010082P00AtanShifted.hi = N3.frac (1018339543509631756160186287059634937183412729339749496552010206620933277354230220158634945940190630916773656336446577240235109143764607384637556011146265745720132355229553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed92a3ca4320134f
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1018339543507993658090483740991672336443117395624262072934847404936705208145491017287537254361714300899438172562397389157827873512689323004779001339784008073042981677430927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1018339543507993658090483740991672336443117395624262072934847404936705208145491017287537254361714300899438172562397389157827873512689323004779001339784008073042981677430927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G010082P00AtanSeries.lo) = q11EdgeS005G010082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1018339543509631756160186287059634937183412729339749496552010206620933277354230220158634945940190630916773656336446577240235109143764607384637556011146265745720132355229553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1018339543509631756160186287059634937183412729339749496552010206620933277354230220158634945940190630916773656336446577240235109143764607384637556011146265745720132355229553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G010082P00AtanSeries.hi) = q11EdgeS005G010082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G010082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2f10be71fb638c58 : q11EdgeS005G010082P00AtanPositive.lo = N3.frac (1018339543507993658090483740991672336443117395624262072934847404936705208145491017287537254361714300899438172562397389157827873512689323004779001339784008073042981677430927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8a6f1bcfc76a0b6 : q11EdgeS005G010082P00AtanPositive.hi = N3.frac (1018339543509631756160186287059634937183412729339749496552010206620933277354230220158634945940190630916773656336446577240235109143764607384637556011146265745720132355229553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G010082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082P00AtanPositive_exact : atanP q11EdgeS005G010082P00AtanMagnitude = q11EdgeS005G010082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082P00AtanMagnitude q11EdgeS005G010082P00AtanReduced q11EdgeS005G010082P00AtanShifted q11EdgeS005G010082P00AtanPositive
    q11EdgeS005G010082P00AtanReduced_exact q11EdgeS005G010082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P00AtanMagnitude = N3.frac (35907338198705385939) (56545784350000000000) := by simp only [q11EdgeS005G010082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (56545784350000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (35907338198705385939 : Int) * 1 ≤ (1 : Int) * 56545784350000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G010082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P00AtanShifted.lo = N3.frac (1018339543507993658090483740991672336443117395624262072934847404936705208145491017287537254361714300899438172562397389157827873512689323004779001339784008073042981677430927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aeb9952ce70d6108
  have hBridge10 : q11EdgeS005G010082P00AtanShifted.hi = N3.frac (1018339543509631756160186287059634937183412729339749496552010206620933277354230220158634945940190630916773656336446577240235109143764607384637556011146265745720132355229553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed92a3ca4320134f
  have hBridge11 : q11EdgeS005G010082P00AtanPositive.lo = N3.frac (1018339543507993658090483740991672336443117395624262072934847404936705208145491017287537254361714300899438172562397389157827873512689323004779001339784008073042981677430927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f10be71fb638c58
  have hBridge12 : q11EdgeS005G010082P00AtanPositive.hi = N3.frac (1018339543509631756160186287059634937183412729339749496552010206620933277354230220158634945940190630916773656336446577240235109143764607384637556011146265745720132355229553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8a6f1bcfc76a0b6
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (1018339543507993658090483740991672336443117395624262072934847404936705208145491017287537254361714300899438172562397389157827873512689323004779001339784008073042981677430927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1018339543507993658090483740991672336443117395624262072934847404936705208145491017287537254361714300899438172562397389157827873512689323004779001339784008073042981677430927 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G010082P00AtanShifted.lo = q11EdgeS005G010082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (1018339543509631756160186287059634937183412729339749496552010206620933277354230220158634945940190630916773656336446577240235109143764607384637556011146265745720132355229553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1018339543509631756160186287059634937183412729339749496552010206620933277354230220158634945940190630916773656336446577240235109143764607384637556011146265745720132355229553 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G010082P00AtanShifted.hi = q11EdgeS005G010082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G010082P00AtanValue_exact : atanI q11EdgeS005G010082P00AtanArgument = q11EdgeS005G010082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G010082P00AtanArgument q11EdgeS005G010082P00AtanMagnitude q11EdgeS005G010082P00AtanPositive q11EdgeS005G010082P00AtanValue
    q11EdgeS005G010082P00AtanMagnitude_exact q11EdgeS005G010082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P00AtanArgument = N3.frac (35907338198705385939) (56545784350000000000) := by simp only [q11EdgeS005G010082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (56545784350000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 56545784350000000000 ≤ (35907338198705385939 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G010082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G010082P00AtanPositive.lo = N3.frac (1018339543507993658090483740991672336443117395624262072934847404936705208145491017287537254361714300899438172562397389157827873512689323004779001339784008073042981677430927) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f10be71fb638c58
  have hBridge10 : q11EdgeS005G010082P00AtanPositive.hi = N3.frac (1018339543509631756160186287059634937183412729339749496552010206620933277354230220158634945940190630916773656336446577240235109143764607384637556011146265745720132355229553) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c8a6f1bcfc76a0b6
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (622068134714 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1018339543507993658090483740991672336443117395624262072934847404936705208145491017287537254361714300899438172562397389157827873512689323004779001339784008073042981677430927 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 711098534093629863023146597670498161259108786916618060320465029804627629603038224753160493663191436433539082401431547780611061575334130698571622854549889764621507574628352 rfl
  have hInt13 : (1018339543507993658090483740991672336443117395624262072934847404936705208145491017287537254361714300899438172562397389157827873512689323004779001339784008073042981677430927 : Int) * 1099511627776 < ((622068134714 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1088826758053363673777929206694726494644194935788580345957304253348330706078706957433325118016744510329909290236824597221954750449927191690187941662826110235378492425371647 rfl
  have hBridge14 : (rdn q11EdgeS005G010082P00AtanPositive.lo) = N3.frac (622068134714) 1099511627776 := root129_rdn_cert (622068134714 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((622068134716 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1018339543509631756160186287059634937183412729339749496552010206620933277354230220158634945940190630916773656336446577240235109143764607384637556011146265745720132355229553 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 712281117022006261539258257157778513848516266774557584664974468382094567386608613933191345230363552359349284941935080022017787250458963658016723392773231232610485170864127 rfl
  have hInt17 : (1018339543509631756160186287059634937183412729339749496552010206620933277354230220158634945940190630916773656336446577240235109143764607384637556011146265745720132355229553 : Int) * 1099511627776 ≤ (622068134716 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1087644175124987275261817547207446142054787455930640821612794814770863768295136568253294266449572394404099087696321064980548024774802358730742841124602768767389514829135872 rfl
  have hBridge18 : (rup q11EdgeS005G010082P00AtanPositive.hi) = N3.frac (622068134716) 1099511627776 := root129_rup_cert (622068134716 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G010082P00AtanValue.lo = N3.frac (311034067357) (549755813888) := by simp only [q11EdgeS005G010082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G010082P00AtanValue.hi = N3.frac (155517033679) (274877906944) := by simp only [q11EdgeS005G010082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (622068134714 : Int) * 549755813888 = (311034067357 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G010082P00AtanPositive.lo) = q11EdgeS005G010082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (622068134716 : Int) * 274877906944 = (155517033679 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G010082P00AtanPositive.hi) = q11EdgeS005G010082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G010082P00 : EV := ⟨⟨((18665710127 : Rat) / 137438953472), ((37331420255 : Rat) / 274877906944)⟩, ⟨((653656261141 : Rat) / 2199023255552), ((653656261143 : Rat) / 2199023255552)⟩, ⟨((311034067357 : Rat) / 549755813888), ((155517033679 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G010082P00AtU_exact : edge q11EdgeS005G010082P00U q11EdgeS005G010082Y = q11EdgeS005G010082P00 := by
  refine q11Edge082_exact q11EdgeS005G010082P00U q11EdgeS005G010082Y q11EdgeS005G010082P00LogArgument q11EdgeS005G010082P00AtanArgument q11EdgeS005G010082P00LogValue q11EdgeS005G010082P00AtanValue q11EdgeS005G010082P00
    q11EdgeS005G010082P00LogArgument_exact q11EdgeS005G010082P00AtanArgument_exact q11EdgeS005G010082P00LogValue_exact q11EdgeS005G010082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G010082P00U = N3.frac (8222780447503533380031) (11394851455513409845000) := by simp only [q11EdgeS005G010082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G010082Y = N3.frac (2589796923230000000) (2278970291102681969) := by simp only [q11EdgeS005G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (11394851455513409845000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 11394851455513409845000 ≤ (8222780447503533380031 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G010082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2278970291102681969 ≤ (2589796923230000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G010082P00LogValue.lo = N3.frac (653656261141) (1099511627776) := by simp only [q11EdgeS005G010082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G010082P00LogValue.hi = N3.frac (653656261143) (1099511627776) := by simp only [q11EdgeS005G010082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (653656261141 : Int) * (2199023255552 : Int) = (653656261141 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P00LogValue.lo) = N3.frac (653656261141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (653656261143 : Int) * (2199023255552 : Int) = (653656261143 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P00LogValue.hi) = N3.frac (653656261143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G010082P00AtanValue.lo = N3.frac (311034067357) (549755813888) := by simp only [q11EdgeS005G010082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G010082P00AtanValue.hi = N3.frac (155517033679) (274877906944) := by simp only [q11EdgeS005G010082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((653656261141 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1545366994411 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P00LogValue.lo) - (1 : Rat)) = N3.frac (-1545366994411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (8222780447503533380031 : Int) * (-1545366994411 : Int) * (25057543344234544216944347709440000 : Int) = (-12707213505860072947801118316006741 : Int) * 11394851455513409845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P00LogValue.lo) - (1 : Rat))) = N3.frac (-12707213505860072947801118316006741) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (752930989910893756518760448 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2589796923230000000 : Int) * (311034067357 : Int) * (752930989910893756518760448 : Int) = (484083576118312006011484375 : Int) * 2278970291102681969 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G010082Y * q11EdgeS005G010082P00AtanValue.lo) = N3.frac (484083576118312006011484375) (752930989910893756518760448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (752930989910893756518760448 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-12707213505860072947801118316006741 : Int) * 752930989910893756518760448 + (484083576118312006011484375 : Int) * 25057543344234544216944347709440000) * (25057543344234544216944347709440000 : Int) = (3403087907357350612261081683993259 : Int) * 25057543344234544216944347709440000 * 752930989910893756518760448 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P00AtanValue.lo)) = N3.frac (3403087907357350612261081683993259) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((653656261143 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1545366994409 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P00LogValue.hi) - (1 : Rat)) = N3.frac (-1545366994409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (8222780447503533380031 : Int) * (-1545366994409 : Int) * (25057543344234544216944347709440000 : Int) = (-12707213505843627386906111249246679 : Int) * 11394851455513409845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P00LogValue.hi) - (1 : Rat))) = N3.frac (-12707213505843627386906111249246679) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (4894051434420809417371942912 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (2589796923230000000 : Int) * (155517033679 : Int) * (4894051434420809417371942912 : Int) = (3146543244779144433306015625 : Int) * 2278970291102681969 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G010082Y * q11EdgeS005G010082P00AtanValue.hi) = N3.frac (3146543244779144433306015625) (4894051434420809417371942912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (4894051434420809417371942912 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25057543344234544216944347709440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-12707213505843627386906111249246679 : Int) * 4894051434420809417371942912 + (3146543244779144433306015625 : Int) * 25057543344234544216944347709440000) * (25057543344234544216944347709440000 : Int) = (3403087907425592111620688750753321 : Int) * 25057543344234544216944347709440000 * 4894051434420809417371942912 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P00AtanValue.hi)) = N3.frac (3403087907425592111620688750753321) (25057543344234544216944347709440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25057543344234544216944347709440000 : Nat) := by decide +kernel
  have hInt79 : (149325681016 : Int) * 25057543344234544216944347709440000 ≤ (3403087907357350612261081683993259 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3403087907357350612261081683993259 : Int) * 1099511627776 < ((149325681016 : Int)+1) * 25057543344234544216944347709440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P00AtanValue.lo))) = N3.frac (149325681016) 1099511627776 := root129_rdn_cert (149325681016 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25057543344234544216944347709440000 : Nat) := by decide +kernel
  have hInt83 : ((149325681020 : Int)-1) * 25057543344234544216944347709440000 < (3403087907425592111620688750753321 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3403087907425592111620688750753321 : Int) * 1099511627776 ≤ (149325681020 : Int) * 25057543344234544216944347709440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P00AtanValue.hi))) = N3.frac (149325681020) 1099511627776 := root129_rup_cert (149325681020 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G010082P00.g.lo = N3.frac (18665710127) (137438953472) := by simp only [q11EdgeS005G010082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (149325681016 : Int) * 137438953472 = (18665710127 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P00AtanValue.lo))) = q11EdgeS005G010082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G010082P00.g.hi = N3.frac (37331420255) (274877906944) := by simp only [q11EdgeS005G010082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (149325681020 : Int) * 274877906944 = (37331420255 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G010082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G010082Y * q11EdgeS005G010082P00AtanValue.hi))) = q11EdgeS005G010082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G010082P00.l.lo = N3.frac (653656261141) (2199023255552) := by simp only [q11EdgeS005G010082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (653656261141 : Int) * 2199023255552 = (653656261141 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P00LogValue.lo) = q11EdgeS005G010082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G010082P00.l.hi = N3.frac (653656261143) (2199023255552) := by simp only [q11EdgeS005G010082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (653656261143 : Int) * 2199023255552 = (653656261143 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G010082P00LogValue.hi) = q11EdgeS005G010082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G010082P00.a.lo = N3.frac (311034067357) (549755813888) := by simp only [q11EdgeS005G010082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (311034067357 : Int) * 549755813888 = (311034067357 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G010082P00AtanValue.lo = q11EdgeS005G010082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G010082P00.a.hi = N3.frac (155517033679) (274877906944) := by simp only [q11EdgeS005G010082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (155517033679 : Int) * 274877906944 = (155517033679 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G010082P00AtanValue.hi = q11EdgeS005G010082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G010082P00_exact : edge (q11EdgeS005G010082X - pinnedEdge 0) q11EdgeS005G010082Y = q11EdgeS005G010082P00 := by
  rw [q11EdgeS005G010082P00U_exact]
  exact q11EdgeS005G010082P00AtU_exact

end Li2Lean.P0.Q11Data
end
